"""Exact Lean 4 Kernel Bridge & Anti-Hallucination Formal Verifier.

Zero third-party dependencies (pure Python stdlib + external `lean` binary).
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

STANDARD_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
CONSTRUCTIVE_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS: frozenset[str] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

_DIAG_RE = re.compile(r"^(?P<file>[^:]+):(?P<line>\d+):(?P<col>\d+):\s*(?P<sev>error|warning|info):\s*(?P<msg>.*)$")
_NO_AXIOMS_RE = re.compile(r"^'(?P<thm>[^']+)' does not depend on any axioms\s*$")
_DEP_AXIOMS_RE = re.compile(r"^'(?P<thm>[^']+)' depends on axioms:\s*\[(?P<axioms>[^\]]*)\]\s*$")
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
_END_NS_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
_THEOREM_RE = re.compile(r"^\s*(?:protected\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b")
_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")


@dataclass(frozen=True)
class LeanDiagnostic:
    """Single structured diagnostic emitted by the Lean 4 kernel."""

    severity: str  # "error" | "warning" | "info"
    line: int
    column: int
    message: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "severity": self.severity,
            "line": self.line,
            "column": self.column,
            "message": self.message,
        }


@dataclass(frozen=True)
class TheoremCertificate:
    """Machine-checkable proof certificate for one Lean 4 theorem."""

    theorem: str
    verified: bool
    axioms: tuple[str, ...]
    unauthorized_axioms: tuple[str, ...]
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem": self.theorem,
            "verified": self.verified,
            "axioms": list(self.axioms),
            "unauthorized_axioms": list(self.unauthorized_axioms),
            "reason": self.reason,
        }


@dataclass(frozen=True)
class LeanVerificationReport:
    """Complete deterministic verification report from the Lean 4 kernel."""

    status: str  # "verified" | "failed" | "rejected_axioms" | "lean_unavailable"
    source_name: str
    source_sha256: str
    lean_version: str | None
    theorems: tuple[TheoremCertificate, ...]
    diagnostics: tuple[LeanDiagnostic, ...]
    elapsed_ms: int
    exit_code: int | None = None

    @property
    def verified(self) -> bool:
        return self.status == "verified"

    @property
    def verified_theorems(self) -> list[str]:
        return [t.theorem for t in self.theorems if t.verified]

    @property
    def rejected_theorems(self) -> list[str]:
        return [t.theorem for t in self.theorems if not t.verified]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "verified": self.verified,
            "source_name": self.source_name,
            "source_sha256": self.source_sha256,
            "lean_version": self.lean_version,
            "elapsed_ms": self.elapsed_ms,
            "exit_code": self.exit_code,
            "theorem_count": len(self.theorems),
            "verified_count": len(self.verified_theorems),
            "theorems": [t.to_dict() for t in self.theorems],
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def discover_theorems(source: str) -> list[str]:
    """Discover fully-qualified theorem names in a Lean 4 source file.

    Tracks nested `namespace Foo ... end Foo` blocks and ignores block/line comments.
    """
    # Strip /- ... -/ block comments (non-nested approximation sufficient for clean files)
    cleaned = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    ns_stack: list[list[str]] = []
    found: list[str] = []

    for raw_line in cleaned.splitlines():
        line = raw_line.split("--", 1)[0]
        m_ns = _NAMESPACE_RE.match(line)
        if m_ns:
            parts = m_ns.group(1).split(".")
            ns_stack.append(parts)
            continue
        m_end = _END_NS_RE.match(line)
        if m_end and ns_stack:
            target = m_end.group(1)
            if target is None or ".".join(ns_stack[-1]) == target:
                ns_stack.pop()
            continue
        m_thm = _THEOREM_RE.match(line)
        if m_thm:
            name = m_thm.group(1)
            prefix = [p for frame in ns_stack for p in frame]
            fq = ".".join(prefix + [name]) if prefix else name
            if fq not in found:
                found.append(fq)
    return found


def discover_imports(source: str) -> list[str]:
    """Return all module names imported at the top of a Lean 4 file."""
    imports: list[str] = []
    for raw_line in source.splitlines():
        line = raw_line.split("--", 1)[0]
        m = _IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))
    return imports


def _locate_lean(explicit: str | Path | None = None) -> str | None:
    if explicit is not None:
        p = Path(explicit).expanduser()
        return str(p) if p.is_file() else None
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin:
        p = Path(env_bin).expanduser()
        if p.is_file():
            return str(p)
    found = shutil.which("lean")
    if found:
        return found
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        p = Path(elan_home).expanduser() / "bin" / "lean"
        if p.is_file():
            return str(p)
    elan_bin = Path.home() / ".elan" / "bin" / "lean"
    if elan_bin.is_file():
        return str(elan_bin)
    local_bin = Path.home() / ".local" / "bin" / "lean"
    if local_bin.is_file():
        return str(local_bin)
    local_share = Path.home() / ".local" / "share" / "lean4" / "bin" / "lean"
    if local_share.is_file():
        return str(local_share)
    tmp_lean = Path("/tmp/lean4/bin/lean")
    if tmp_lean.is_file():
        return str(tmp_lean)
    return None


def _parse_diagnostics(output: str) -> list[LeanDiagnostic]:
    diags: list[LeanDiagnostic] = []
    for line in output.splitlines():
        m = _DIAG_RE.match(line.strip())
        if m:
            diags.append(
                LeanDiagnostic(
                    severity=m.group("sev"),
                    line=int(m.group("line")),
                    column=int(m.group("col")),
                    message=m.group("msg").strip(),
                )
            )
    return diags


def _parse_printed_axioms(output: str) -> dict[str, tuple[str, ...]]:
    """Parse Lean 4 `#print axioms` output into {theorem_name: (axiom, ...)}."""
    parsed: dict[str, tuple[str, ...]] = {}
    for raw_line in output.splitlines():
        line = raw_line.strip()
        # Strip optional file:line:col: info: prefix
        m_diag = _DIAG_RE.match(line)
        if m_diag:
            line = m_diag.group("msg").strip()
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none:
            parsed[m_none.group("thm")] = ()
            continue
        m_dep = _DEP_AXIOMS_RE.match(line)
        if m_dep:
            raw_list = m_dep.group("axioms").strip()
            axioms = tuple(a.strip() for a in raw_list.split(",") if a.strip())
            parsed[m_dep.group("thm")] = axioms
    return parsed


class LeanBridge:
    """Zero-trust bridge to the Lean 4 type-checking kernel."""

    def __init__(
        self,
        lean_bin: str | Path | None = None,
        *,
        allowed_axioms: frozenset[str] = STANDARD_AXIOMS,
        timeout_sec: float = 60.0,
    ):
        self.lean_bin = _locate_lean(lean_bin)
        self.allowed_axioms = frozenset(allowed_axioms) - FORBIDDEN_AXIOMS
        self.timeout_sec = float(timeout_sec)
        self._version_cache: str | None = None

    def available(self) -> bool:
        return self.version() is not None

    def version(self) -> str | None:
        if not self.lean_bin:
            return None
        if self._version_cache is None:
            try:
                proc = subprocess.run(
                    [self.lean_bin, "--version"],
                    capture_output=True,
                    text=True,
                    timeout=5.0,
                    check=False,
                )
            except (OSError, subprocess.TimeoutExpired):
                return None
            if proc.returncode == 0 and proc.stdout.strip():
                self._version_cache = proc.stdout.strip().splitlines()[0]
        return self._version_cache

    def _run_lean(
        self,
        args: list[str],
        *,
        lean_path: Path | None = None,
        cwd: Path | None = None,
    ) -> subprocess.CompletedProcess[str]:
        assert self.lean_bin is not None
        env = dict(os.environ)
        if lean_path is not None:
            prev = env.get("LEAN_PATH", "")
            env["LEAN_PATH"] = f"{lean_path}{os.pathsep}{prev}" if prev else str(lean_path)
        return subprocess.run(
            [self.lean_bin, *args],
            capture_output=True,
            text=True,
            timeout=self.timeout_sec,
            cwd=str(cwd) if cwd else None,
            env=env,
            check=False,
        )

    def _audit_output(
        self,
        *,
        source_name: str,
        source_hash: str,
        theorems: list[str],
        output: str,
        exit_code: int,
        elapsed_ms: int,
    ) -> LeanVerificationReport:
        diags = tuple(_parse_diagnostics(output))
        printed = _parse_printed_axioms(output)
        has_error = exit_code != 0 or any(d.severity == "error" for d in diags)
        sorry_warnings = any("uses 'sorry'" in d.message for d in diags)

        certs: list[TheoremCertificate] = []
        any_rejected_axiom = False
        for thm in theorems:
            if thm not in printed:
                certs.append(
                    TheoremCertificate(
                        theorem=thm,
                        verified=False,
                        axioms=(),
                        unauthorized_axioms=(),
                        reason="theorem not found or failed to elaborate in Lean 4 kernel",
                    )
                )
                continue
            used = printed[thm]
            unauth = tuple(
                ax for ax in used if ax in FORBIDDEN_AXIOMS or ax not in self.allowed_axioms
            )
            if unauth:
                any_rejected_axiom = True
                certs.append(
                    TheoremCertificate(
                        theorem=thm,
                        verified=False,
                        axioms=used,
                        unauthorized_axioms=unauth,
                        reason=f"rejected unauthorized axioms: {list(unauth)}",
                    )
                )
            elif has_error:
                certs.append(
                    TheoremCertificate(
                        theorem=thm,
                        verified=False,
                        axioms=used,
                        unauthorized_axioms=(),
                        reason="file failed Lean 4 kernel type-checking",
                    )
                )
            else:
                certs.append(
                    TheoremCertificate(
                        theorem=thm,
                        verified=True,
                        axioms=used,
                        unauthorized_axioms=(),
                        reason="kernel type-checked with allowed axioms only",
                    )
                )

        if has_error:
            status = "failed"
        elif any_rejected_axiom or sorry_warnings or any(not c.verified for c in certs):
            status = "rejected_axioms"
        else:
            status = "verified"

        return LeanVerificationReport(
            status=status,
            source_name=source_name,
            source_sha256=source_hash,
            lean_version=self.version(),
            theorems=tuple(certs),
            diagnostics=diags,
            elapsed_ms=elapsed_ms,
            exit_code=exit_code,
        )

    def verify_source(
        self,
        source: str,
        *,
        theorems: list[str] | None = None,
        source_name: str = "<memory>",
        lean_path: Path | None = None,
    ) -> LeanVerificationReport:
        """Type-check a standalone Lean 4 snippet/file and audit all theorem axioms."""
        source_hash = _sha256(source)
        target_theorems = discover_theorems(source) if theorems is None else list(theorems)

        if not self.available():
            return LeanVerificationReport(
                status="lean_unavailable",
                source_name=source_name,
                source_sha256=source_hash,
                lean_version=None,
                theorems=tuple(
                    TheoremCertificate(
                        theorem=t,
                        verified=False,
                        axioms=(),
                        unauthorized_axioms=(),
                        reason="lean binary not installed",
                    )
                    for t in target_theorems
                ),
                diagnostics=(),
                elapsed_ms=0,
                exit_code=None,
            )

        audit_lines = ["", "-- MERIDIAN AXIOM KERNEL AUDIT"]
        for thm in target_theorems:
            audit_lines.append(f"#print axioms _root_.{thm}")
        augmented = source.rstrip() + "\n" + "\n".join(audit_lines) + "\n"

        t0 = time.monotonic()
        with tempfile.TemporaryDirectory(prefix="meridian_axiom_") as tmp:
            tmp_file = Path(tmp) / "AuditCheck.lean"
            tmp_file.write_text(augmented, encoding="utf-8")
            proc = self._run_lean([str(tmp_file)], lean_path=lean_path)
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        return self._audit_output(
            source_name=source_name,
            source_hash=source_hash,
            theorems=target_theorems,
            output=combined,
            exit_code=proc.returncode,
            elapsed_ms=elapsed_ms,
        )

    def verify_file(
        self,
        path: str | Path,
        *,
        theorems: list[str] | None = None,
        root_dir: str | Path | None = None,
    ) -> LeanVerificationReport:
        """Verify a `.lean` file, compiling local sibling imports automatically if `root_dir` is given."""
        file_path = Path(path).resolve()
        source = file_path.read_text(encoding="utf-8")
        if root_dir is None:
            return self.verify_source(source, theorems=theorems, source_name=str(file_path))

        reports = self.verify_library(
            Path(root_dir).resolve(),
            targets=[file_path],
            theorems_by_file={file_path.resolve(): theorems} if theorems is not None else None,
        )
        return reports[0]

    def verify_library(
        self,
        root_dir: str | Path,
        *,
        targets: list[Path] | None = None,
        theorems_by_file: dict[Path, list[str]] | None = None,
    ) -> list[LeanVerificationReport]:
        """Compile a multi-file Lean 4 library in topological import order and audit every target file."""
        root = Path(root_dir).resolve()
        all_files = sorted(root.rglob("*.lean"))
        module_to_path: dict[str, Path] = {}
        for fp in all_files:
            rel = fp.relative_to(root).with_suffix("")
            mod_name = ".".join(rel.parts)
            module_to_path[mod_name] = fp

        target_set = (
            [p.resolve() for p in targets]
            if targets is not None
            else list(all_files)
        )

        # Topological sort of dependencies inside root
        visited: set[Path] = set()
        visiting: set[Path] = set()
        order: list[Path] = []

        def dfs(fp: Path) -> None:
            if fp in visited:
                return
            if fp in visiting:
                raise ValueError(f"cyclic Lean import involving {fp}")
            visiting.add(fp)
            src = fp.read_text(encoding="utf-8")
            for imp in discover_imports(src):
                if imp in module_to_path:
                    dfs(module_to_path[imp])
            visiting.remove(fp)
            visited.add(fp)
            order.append(fp)

        for t in target_set:
            dfs(t)

        if not self.available():
            reports = []
            for fp in target_set:
                src = fp.read_text(encoding="utf-8")
                thms = (
                    theorems_by_file[fp]
                    if theorems_by_file and fp in theorems_by_file
                    else discover_theorems(src)
                )
                reports.append(
                    self.verify_source(src, theorems=thms, source_name=str(fp.relative_to(root)))
                )
            return reports

        reports_by_path: dict[Path, LeanVerificationReport] = {}
        with tempfile.TemporaryDirectory(prefix="meridian_lean_build_") as build_tmp:
            build_dir = Path(build_tmp)
            for fp in order:
                rel = fp.relative_to(root)
                olean_path = (build_dir / rel).with_suffix(".olean")
                olean_path.parent.mkdir(parents=True, exist_ok=True)
                src = fp.read_text(encoding="utf-8")
                thms = (
                    theorems_by_file[fp]
                    if theorems_by_file and fp in theorems_by_file
                    else discover_theorems(src)
                )

                # First compile the clean module to .olean so downstream modules can `import` it
                t0 = time.monotonic()
                comp = self._run_lean(
                    ["-R", str(root), "-o", str(olean_path), str(fp)],
                    lean_path=build_dir,
                    cwd=root,
                )
                if comp.returncode != 0:
                    elapsed_ms = int((time.monotonic() - t0) * 1000)
                    combined = (comp.stdout or "") + "\n" + (comp.stderr or "")
                    reports_by_path[fp] = self._audit_output(
                        source_name=str(rel),
                        source_hash=_sha256(src),
                        theorems=thms,
                        output=combined,
                        exit_code=comp.returncode,
                        elapsed_ms=elapsed_ms,
                    )
                    continue

                # Now run a tiny audit wrapper importing the compiled module and calling #print axioms
                mod_name = ".".join(rel.with_suffix("").parts)
                audit_src = f"import {mod_name}\n" + "\n".join(
                    f"#print axioms _root_.{t}" for t in thms
                ) + "\n"
                audit_file = build_dir / f"__audit_{mod_name.replace('.', '_')}.lean"
                audit_file.write_text(audit_src, encoding="utf-8")
                aud = self._run_lean([str(audit_file)], lean_path=build_dir, cwd=root)
                elapsed_ms = int((time.monotonic() - t0) * 1000)
                combined = (
                    (comp.stdout or "")
                    + "\n"
                    + (comp.stderr or "")
                    + "\n"
                    + (aud.stdout or "")
                    + "\n"
                    + (aud.stderr or "")
                )
                reports_by_path[fp] = self._audit_output(
                    source_name=str(rel),
                    source_hash=_sha256(src),
                    theorems=thms,
                    output=combined,
                    exit_code=aud.returncode,
                    elapsed_ms=elapsed_ms,
                )

        return [reports_by_path[fp] for fp in target_set]


def to_meridian_observations(
    reports: list[LeanVerificationReport] | LeanVerificationReport,
    theorem_to_probe: dict[str, str],
    *,
    source: str = "lean4_kernel",
) -> list[dict[str, Any]]:
    """Convert ONLY Lean 4 kernel-verified theorems into MERIDIAN observations.

    Anti-Hallucination Invariant: unverified or `sorry`-tainted theorems are NEVER
    promoted to observations.
    """
    rep_list = [reports] if isinstance(reports, LeanVerificationReport) else list(reports)
    obs: list[dict[str, Any]] = []
    seen: set[str] = set()
    for rep in rep_list:
        if not rep.verified:
            continue
        for cert in rep.theorems:
            if cert.verified and cert.theorem in theorem_to_probe:
                probe = theorem_to_probe[cert.theorem]
                if probe not in seen:
                    seen.add(probe)
                    obs.append(
                        {
                            "probe": probe,
                            "answer": True,
                            "source": source,
                            "theorem": cert.theorem,
                            "source_sha256": rep.source_sha256,
                        }
                    )
    return obs


def emit_obligation(
    name: str,
    statement: str,
    *,
    namespace: str = "MeridianObligations",
    imports: list[str] | None = None,
    context_comment: str = "",
) -> str:
    """Emit a typed Lean 4 proof obligation skeleton for an unresolved MERIDIAN claim."""
    lines: list[str] = []
    for imp in imports or []:
        lines.append(f"import {imp}")
    if imports:
        lines.append("")
    if context_comment:
        lines.append(f"/-! {context_comment} -/")
    lines.append(f"namespace {namespace}")
    lines.append("")
    lines.append(f"-- MERIDIAN UNRESOLVED OBLIGATION (blocked until sorry-free Lean 4 proof):")
    lines.append(f"theorem {name} : {statement} := by")
    lines.append("  sorry")
    lines.append("")
    lines.append(f"end {namespace}")
    return "\n".join(lines) + "\n"


def audit_proof_strategy(
    world_cert: dict[str, Any],
    lean_reports: list[LeanVerificationReport],
) -> dict[str, Any]:
    """Unify MERIDIAN's finite WorldCertificate with AXIOM's infinite-domain Lean 4 reports."""
    all_theorems = [t for r in lean_reports for t in r.theorems]
    verified_thms = [t.theorem for t in all_theorems if t.verified]
    rejected_thms = [t.to_dict() for t in all_theorems if not t.verified]
    lean_ok = bool(lean_reports) and all(r.verified for r in lean_reports)
    finite_ok = world_cert.get("epistemic_status") in ("consistent", "repaired")

    return {
        "world": world_cert.get("world"),
        "finite_epistemic_status": world_cert.get("epistemic_status"),
        "consistent_worlds": world_cert.get("consistent_worlds"),
        "lean_kernel_status": "verified" if lean_ok else (
            lean_reports[0].status if lean_reports else "none"
        ),
        "lean_version": lean_reports[0].lean_version if lean_reports else None,
        "verified_theorems_count": len(verified_thms),
        "verified_theorems": verified_thms,
        "rejected_theorems": rejected_thms,
        "combined_soundness": bool(lean_ok and finite_ok),
        "reports": [r.to_dict() for r in lean_reports],
    }
