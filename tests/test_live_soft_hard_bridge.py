"""Live end-to-end Soft <-> Hard Bridge test: ChronoWeave + RIS handoff + 11 Exact Engines + NEXUS AI.

Runs with an interpreter that has `chronoweave` and `nexus_ai` installed
(e.g. `../nexus-ai/.venv/bin/python`). Automatically skips if optional soft
packages are absent from the active Python environment.
"""

import asyncio
import importlib.util
import json
import unittest
from pathlib import Path

from meridian import (
    WorldKernel,
    chronoweave_corroborate_weights,
    load_world,
    nexus_constrained_preflight,
    ris_hypothesis_handoff,
)

ROOT = Path(__file__).resolve().parent.parent
HAS_SOFT_STACK = (
    importlib.util.find_spec("chronoweave") is not None
    and importlib.util.find_spec("nexus_ai") is not None
)


@unittest.skipUnless(HAS_SOFT_STACK, "requires chronoweave and nexus_ai installed")
class LiveSoftHardBridgeTests(unittest.TestCase):
    def test_live_chronoweave_ris_meridian_nexus_loop(self):
        # 1. Soft RIS candidate handoff (real audited fixture from ABYSS if present, else synthetic)
        ris_fixture = ROOT.parent / "abyss/integrations/ris_result.json"
        if ris_fixture.exists():
            raw_ris = json.loads(ris_fixture.read_text("utf-8"))["candidate"]
        else:
            raw_ris = {"nodes": [0, 1], "type": "vehicle", "cosine": 1.0}
        ris_hyp = ris_hypothesis_handoff(raw_ris)
        self.assertTrue(ris_hyp["propose_same_entity"])
        self.assertFalse(ris_hyp["irreversible_merge_executed"])

        # 2. Live ChronoWeave temporal + multi-source corroboration -> KEEL integer weights!
        now = 1_700_000_000.0
        cw = chronoweave_corroborate_weights(
            [
                {
                    "key": "calibrated_sonar",
                    "text": "IRIS acoustic beacon confirmed on primary sonar channel",
                    "source_id": "sonar_primary",
                    "source_group": "calibrated_array",
                    "timestamp": now - 10,
                    "support": 5.0,
                    "contradiction": 0.0,
                },
                {
                    "key": "noisy_relay",
                    "text": "NOX echo fragment received via stale relay",
                    "source_id": "relay_7",
                    "source_group": "unverified_relay",
                    "timestamp": now - 86400 * 14,
                    "support": 0.5,
                    "contradiction": 2.0,
                },
            ],
            query="Which acoustic beacon is confirmed on primary sonar?",
            now=now,
            scale=10,
        )
        w_sonar = cw["keel_weights"]["calibrated_sonar"]
        w_relay = cw["keel_weights"]["noisy_relay"]
        # Corroborated fresh sonar MUST outweigh stale contradicted relay!
        self.assertGreater(w_sonar, w_relay)

        # 3. Feed ChronoWeave weights into MERIDIAN's 11-engine WorldKernel!
        spec = load_world(ROOT / "examples/abyssal_station.json")
        with WorldKernel(spec, dynamic_source_weights=cw["keel_weights"]) as kernel:
            kernel.observe("ping_iris", True, source="calibrated_sonar")
            kernel.observe("ping_nox", True, source="noisy_relay")
            cert = kernel.certify(criterion="minimax_regret")

        # KEEL automatically drops noisy_relay (lower ChronoWeave weight) and proves IRIS cautiously!
        self.assertEqual(cert["epistemic_status"], "repaired")
        self.assertEqual(cert["repair"]["optimal_repairs"][0]["retracted"], ["@2:ping_nox"])
        self.assertEqual(cert["truths"]["sender_is_iris"]["answer"]["status"], "true")

        # 4. Feed the exact WorldCertificate + ChronoWeave ranked texts into LIVE NEXUS AI!
        evidence_texts = [item["text"] for item in cw["ranked_evidence"]]
        nx = asyncio.run(
            nexus_constrained_preflight(
                cert,
                evidence_texts,
                budget_usd=0.01,
                local_only=True,
                execute_demo=True,
            )
        )
        self.assertEqual(nx["preflight"]["backend"], "demo")
        self.assertTrue(nx["zero_budget_rejected"])
        self.assertEqual(nx["model_calls_executed"], 1)
        self.assertIn("Abyssal Station", nx["demo_reply_preview"])


if __name__ == "__main__":
    unittest.main()
