# WORLD ARCHITECTURE — Complete 16-Module Blueprint for the Final AI

> *"Costruire un mondo diverso, un insieme di verità e ottimalità, così che emerga un'AI diversa."*

## 1. Mappa completa di tutti i 16 moduli del Mondo

| # | Livello | Repository | Domanda esatta | Garanzia matematica |
|---:|---|---|---|---|
| 1 | **Identità (Soft)** | `relational-identity-structure` (RIS) | Chi condivide firma relazionale? | Similarità coseno su grafo tipizzato (non forza merge irreversibili) |
| 2 | **Memoria (Soft)** | `ChronoWeave` | Quali evidenze sono fresche e corroborate? | Punteggio auditabile (semantica + recenza + corroborazione multi-sorgente + WAL) |
| 3 | **Inferenza (Soft)** | `nexus-ai` | Quale modello/contesto rispetta il budget? | Routing a costo minimo vincolato + preflight + rifiuto budget zero |
| 4 | **Storia Reversibile** | `strata` | Quali osservazioni/ritiri sono attivi su ogni ramo? | Journal SQLite append-only, branch/fork/diff, concurrency control |
| 5 | **Verità Logica Esatta** | `rift` | Cosa resta vero in *ogni* mondo compatibile? | ROBDD esatto, conteggio esatto, minima distanza di Hamming, core irriducibile |
| 6 | **Sensing Ottimo** | `parallax` | Quale misura risolve un dubbio al minimo costo? | Politica adattiva minimax esatta con budget o certificato `unobservable` |
| 7 | **Workbench** | `abyss` | Come esplorare e riprodurre scenari offline? | CLI, viewer HTML standalone, replay, MCP |
| 8 | **Riparazione & Verità Cauta** | `keel` | Se le prove si contraddicono, qual è la riparazione ottima e cosa resta vero in *tutte* le riparazioni ottime? | All-MUS & All-MCS esatti via ROBDD hitting-set duality, MaxSAT pesato, revisione AGM, verità paraconsistente cauta |
| 9 | **Decisione Sicura & VoI** | `fulcrum` | Quale azione è sicura al 100% e ottima — e quando comprare una misura ha VoI positivo? | Safety invariants universali, Wald Maximin, Savage Minimax-Regret su ROBDD, frontiera di Pareto, DP Sense-Then-Act |
| 10 | **Causalità & Controllo** | `prism` | Cosa cambia con `do(X)` invece di `observe(X)` — e qual è l'intervento minimo che garantisce il goal? | SCM su ROBDD, Rete Gemella di Pearl (Rung 3), causalità attuale Halpern-Pearl, controllo universale minimo |
| 11 | **Probabilità Onesta (Credale)** | `umbra` | Quali sono i limiti esatti $[P_{\min}, P_{\max}]$ senza inventare prior puntuali? | WMC esatto su ROBDD con `Fraction`, teorema dei vertici multilineari, Dilatazione Epistemica, $\Gamma$-Maximin |
| 12 | **Epistemica Multi-Agente & Giochi** | `vigil` | Cosa sa ogni agente, cosa è conoscenza comune, un messaggio fa leak di un segreto, e cosa regge contro un avversario? | Logica epistemica $S5_n$ ($K, M, Kw, E, D, C$, annunci pubblici), privacy/non-leak, Nash, IESDS, Stackelberg, Security |
| 13 | **Verità Temporale & Sintesi** | `epoch` | Cosa vale *per sempre* ($AG$), qual è il piano sicuro più breve ($EF$), e quali stati sicuri ora sono *trappole* future ($\nu Z$)? | Model checking esatto $AG, EF, AF$, controesempi minimi, sintesi di controllori senza stati-trappola |
| 14 | **Consenso Collettivo Senza Paradossi** | `concord` | Come unire più AI/esperti senza cadere nel Paradosso Discorsivo o nei cicli di Condorcet? | Aggregazione Kemeny-Hamming in $O(|\text{ROBDD}|)$, Condorcet, Kemeny-Young (DP esatta), Schulze, audit manipolabilità |
| 15 | **Astrazione & Bisimulazione Esatta** | `quotient` | Quanto possiamo comprimere il mondo dimostrando di non perdere *nessuna* verità rilevante? | Proiezione esistenziale ROBDD ($\exists H. S$), irrilevanza decisionale, simmetrie di scambio, quoziente di bisimulazione forte ($M / {\sim}$) |
| 16 | **Dimostrazione Formale & Proof-Search su Domini Infiniti** | `axiom` *(Lean 4 Bridge + Prover)* | Un teorema vale per *tutti* gli $n \in \mathbb{N}$ senza `sorry` né assiomi nascosti — e possiamo cercarne la dimostrazione in automatico? | Kernel Lean 4 + audit `#print axioms`, loop autonomo `AxiomProver` (`STRATA` + `ChronoWeave` + `NEXUS AI`/Ollama), rifiuto rigoroso di `sorryAx`/assiomi custom, **9 moduli / 76 teoremi `PvsNP`** (Cook–Levin `Circuit-SAT ≤_p 3-SAT`, lower bound esponenziali `PARITY` $2^{n-1}$ & Decision Tree $D(\text{PARITY}_n) \ge n$, Restrizioni booleane, `PHP_n`, Time Hierarchy, Cook–Reckhow, Proof Width BSW, barriere BGS/RR/AW) |
| ★ | **Kernel Unificato + Live Soft↔Hard Bridges** | `meridian` | Come fondiamo i 16 moduli in un unico loop verificabile pronto per l'AI finale? | `WorldKernel` a 12 motori esatti, bridge live `ChronoWeave → KEEL`, `RIS → RIFT`, `Lean 4 ↔ STRATA/RIFT`, `WorldCertificate → NEXUS AI`, server MCP stdio a 16 tool |

---

## 2. I 13 Invarianti di Verità per l'AI Finale

1. **Non-Allucinazione (`RIFT`)**: nessuna ipotesi `split` può essere spacciata per fatto; vengono esposti i due mondi testimoni minimi.
2. **Reversibilità (`STRATA`)**: ogni credenza è versionata, ramificabile e ritirabile atomicamente.
3. **Non-Esplosione (`KEEL`)**: le contraddizioni producono riparazioni ottime pesate e verità caute, mai compromessi inventati.
4. **Sicurezza Universale (`FULCRUM`)**: nessuna azione passa se viola `safe_if` anche in un solo mondo compatibile.
5. **Ottimalità Economica (`PARALLAX + FULCRUM + NEXUS`)**: nessuna misura o chiamata LLM avviene con VoI negativo o fuori budget.
6. **Causalità Vera (`PRISM`)**: nessuna decisione confonde `observe()` con `do()`; il controllo garantito regge su ogni stato esogeno $U$.
7. **Onestà Probabilistica (`UMBRA`)**: mai inventare una probabilità puntuale quando sono noti solo intervalli $[P_{\min}, P_{\max}]$.
8. **Privacy Epistemica & Robustezza Strategica (`VIGIL`)**: mai emettere un messaggio che svela un segreto a un avversario; contro agenti strategici usare garanzie Stackelberg / Security.
9. **Assenza di Stati-Trappola nel Tempo (`EPOCH`)**: mai entrare in uno stato sicuro al passo $t$ ma condannato al passo $t+k$ (fuori dal punto fisso $\nu Z$).
10. **Consenso Collettivo Coerente (`CONCORD`)**: mai aggregare più modelli/agenti con maggioranza ingenua se genera un paradosso logico o ciclico; usare consenso Kemeny/Schulze e verificare la resistenza alla manipolazione.
11. **Compressione Senza Perdita di Verità (`QUOTIENT`)**: ogni astrazione o riduzione dello stato deve preservare esattamente le verità osservabili e temporali ($M \sim M/{\sim}$).
12. **Separazione Soft/Hard (`MERIDIAN`)**: `RIS`, `ChronoWeave` e l'LLM in `NEXUS` propongono ipotesi, pesi di corroborazione e spiegazioni, ma **non possono mai violare un `WorldCertificate` del kernel**.
13. **Soundness su Domini Infiniti (`AXIOM / Lean 4`)**: nessun teorema su domini infiniti (es. $\forall n \in \mathbb{N}$, classi di complessità, barriere su P vs NP) è mai promosso a verità certificata se non è type-checked dal kernel **Lean 4** con audit `#print axioms` pulito (zero `sorryAx`, zero `Lean.trustCompiler`, zero assiomi non autorizzati).
