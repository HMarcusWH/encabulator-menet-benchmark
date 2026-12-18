# Claims, evidence and re-check commands

Labels are defined in `README.md`. "Report" means `report/REPORT.md`; § numbers refer to it. Commands run from the
repository root. `recheck` means `python3 scripts/recheck_offline.py` (standard library only, a few seconds).

## arXiv:2612.26226 (Menet, graph Lie algebras)

| # | Claim | Label | Evidence | Re-check |
|---|---|---|---|---|
| L1 | Menet's `GraphLie` library builds on Lean v4.36.0 (and 4.35.0); its 35 audited declarations use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit`, `axiom`, `native_decide` (§1.1) | Lean | `lie/lean/axioms/verify_axioms.txt`, `verify_axioms_lean435.txt` | `lie/lean/build.sh` |
| L2 | Menet's `verify_dimensions.py` prints `ALL CHECKS PASSED` (§1.1) | Comp | `lie/results/menet_verify_output.txt` | `scripts/fetch_menet_anc.sh`, then `python3 third_party/menet-2612.26226v1/anc/scripts/verify_dimensions.py` |
| L3 | Independent computation of Der, QDer, GDer, Cent, QCent, Comm on all 208 graphs with ≤ 6 vertices, and of the biderivation spaces on all 52 with ≤ 5, over Q, F_2, F_3, F_(2^31−1): 0 mismatches with the paper in char ≠ 2 (§1.1) | Comp | `lie/results/lie_ops_n6_*.json`, `lie_run_*.log` | `python3 lie/checker/run_lie.py 6 0 5`; `python3 lie/checker/run_lie.py 6 2,3,2147483647 5` |
| L4 | Over every field: GDer = QDer; the block characterizations of Comm and Cent; both connectivity criteria; Cent ⊆ Comm ⊆ QCent; necessary block conditions on QCent (§1.3) | Lean | `lie/lean/GraphLie/AnyCharacteristic.lean`, `lie/lean/axioms/verify_anychar_axioms.txt` | `lie/lean/build.sh` |
| L5 | Over F_2: the leaf shift on K_2 is a quasi-centroid map that is not commuting; K_1 has a non-inner skew-symmetric biderivation (§1.3) | Lean | `qcent_ne_comm_F2`, `skewBider_rigidity_fails_F2` in `AnyCharacteristic.lean` | `lie/lean/build.sh` |
| L6 | Over F_2, dim QCent = dim Comm + #(degree-1 vertices) on all 208 graphs with ≤ 6 vertices (they differ on 105); Cent and Comm keep their formulas; GDer = QDer (§1.3) | Comp | `lie/results/lie_ops_n6_p2-3-2147483647.json` (records with `p = 2`) | `python3 lie/checker/run_lie.py 6 2,3,2147483647 5` |
| L7 | Skew-symmetric biderivation rigidity fails in char 2 on exactly K_1 and C_5 among the 52 graphs with ≤ 5 vertices (§1.3) | Comp | `skew_rigidity_char2` in the same records | same |
| L8 | For all 52 graphs with ≤ 5 vertices and Der, QCent, Comm, Cent: A-block dimensions over Q, F_2, F_3, F_5 from Smith forms equal Menet's closed forms (with the char-2 QCent correction); the only invariant factors ≠ 1 are 2's in QCent, one per degree-1 vertex (§3.1 a, b) | Enc | `encabulator/results/lie/summary.json`, `lie/components/*.json` | `recheck lie` |
| L9 | All 550 coordinates that Menet's theorems force to vanish on the 18 graphs with ≤ 4 vertices: inconsistency certificate, exported to Lean, compiled (§3.1 c) | Enc + Lean | `encabulator/results/lie/functionals/*.json`, `encabulator/lean/exports/lie/` | `recheck lie`; `scripts/compile_exports.sh lie` |
| L10 | 530 of the 550 vanish over every field (integer row-lattice combination); the other 20 are exactly the QCent entries A_{w,u} with N(w) = {u}, each with an explicit F_2 counterexample (§3.1 c) | Enc | same records (`integer_solve`, `char_p_counterexample`) | `recheck lie` |
| L11 | Connectivity ⇔ Cent A-block of dimension 1, on all 33 graphs with 2–5 vertices and no isolated vertex, with spanning-tree or cut certificates (§3.1 d) | Enc | `encabulator/results/connectivity/connectivity_vs_centroid.json` | `recheck connectivity` |
| L12 | Families P_n, C_n, K_{1,n−1}: fitted law (x−1)³ and 24 forecasts, all equal to Menet's formulas; the K_n fit on 4 samples is spurious and flagged `sample_only` (§3.1 e) | Enc (extrapolation) | `encabulator/results/families/families.json`, `Recurrence.lean` | inspect; `python3 encabulator/drivers/enc_families.py` with the Encabulator |
| L13 | Integral Chevalley–Eilenberg homology of n_G for K_2, K_2+K_1, P_3, K_2+2K_1 is torsion-free, with the Betti numbers of §3.1 f | Enc | `encabulator/results/homology/chevalley_eilenberg.json` | `python3 encabulator/drivers/enc_homology.py` with the Encabulator |

## arXiv:2611.26896 (cyclic and dihedral Ramsey numbers)

| # | Claim | Label | Evidence | Re-check |
|---|---|---|---|---|
| R1 | Theorem 1.3, k = 2: all pairs of caterpillar classes of orders 2–6, 190 cyclic and 91 dihedral cases, 0 disagreements (§2.1) | SAT | `ramsey/results/ramsey_verify.log` (summary lines only) | `python3 ramsey/sat/run_ramsey_verify.py` |
| R2 | Theorem 1.4: 159 cases, 0 disagreements (§2.1) | SAT | `ramsey/results/ramsey_verify2.json` | `python3 ramsey/sat/run_ramsey_verify2.py 6 300` |
| R3 | Theorem 1.5: 158 cases, 157 confirmed, 1 undecided (S_5, S_5, M_8), 0 disagreements (§2.1) | SAT | same | same |
| R4 | Theorem 1.3, k = 3: random sample (seed 1) of class triples of orders 2–5, 85 cyclic and 75 dihedral cases: 144 confirmed, 16 undecided (time limit), 0 disagreements (§2.1) | SAT | `ramsey/results/k3_cyc.jsonl`, `k3_dih.jsonl` | `python3 ramsey/sat/run_k3.py cyc 300`; `... dih 300` |
| R5 | Problem 5.1: the exact values in the table of §2.2 | SAT | `ramsey/results/ramsey_explore_p51.json`, `ramsey_p51_*.json`, `m4x8.log` | `python3 ramsey/sat/run_ramsey_explore.py p51`; `run_p51_extra.py 1500`; `run_p51_probe.py 1200`; `run_m4x8.py` |
| R6 | R_cyc(M_4, …, M_4) = R_dih(…) = min{n : n − ⌊√(2n+1/4) − 1/2⌋ > ℓ} for every ℓ (§2.2), via Fabila-Monroy–Jonsson–Valtr–Wood (arXiv:1804.01057) | Proof; SAT for ℓ = 1…8 | report §2.2; `ramsey/results/m4x8.log` | read the proof |
| R7 | Problem 5.2: 77 cases, all R = base + 1 (§2.3) | SAT; Conj beyond | `ramsey/results/ramsey_explore_p52.json` | `python3 ramsey/sat/run_ramsey_explore.py p52 900` |
| R8 | Partial answer to Problem 5.3: the star value holds for all a_j even, and for r = 1, t_2 = 0 (§2.4) | Proof | report §2.4 | read the proof |
| R9 | "+1" exceptions to the star value: 8 of 16 cyclic classes at (7,8); every non-star cyclic class at (5,12), (5,16), (7,12); the dihedral path at (5,12) and (5,16): 31 explicit colourings (§2.4) | Cert | `ramsey/certificates/p53_certificates.json`, `cert_*.json` | `recheck colourings` |
| R10 | At (9,8): 38 of 63 non-star cyclic classes are exceptions, all 35 dihedral classes have the star value; no exceptions at (9,4) (§2.4) | SAT | `ramsey/results/p53_map2.json`, `p53_map2.log` | `python3 ramsey/sat/run_p53_map2.py 3000` |
| R11 | Necessary condition for any exception (a odd, b ≡ 0 mod 4): extremal red graph, exactly (b−2)/2 blue edges per layer, Σ v·deg(v) ≡ 0 (mod n), hence not regular; all 31 witnesses satisfy it (§2.4) | Proof; Cert for the 31 | report §2.4 | `recheck colourings` |
| R12 | For odd a ≥ 5 there is b_0(a) with every non-star class an exception for b ≥ b_0(a), b ≡ 0 mod 4 (§2.4) | Conj | the table in §2.4 | — |
| R13 | The arithmetic of every counting upper bound used: Theorem 1.5 (48 non-parity cases), Theorem 1.3 with two caterpillars (36), the "+1" bound (12), step (i) of the necessary condition (24): 120 Farkas certificates, each LP re-derived from the paper's bounds (§3.2) | Enc + Lean | `encabulator/results/ramsey/lp/`, `encabulator/lean/exports/ramsey/` | `recheck ramsey`; `scripts/compile_exports.sh ramsey` |
| R14 | In the 16 parity cases of Theorem 1.5 (a odd, b ≡ 0 mod 4, a ≤ 9, b ≤ 16) counting is exactly tight: the caps sum to C(N, 2) (§3.2) | Enc + Lean | `encabulator/results/ramsey/lp_feasible/`, `encabulator/lean/exports/ramsey_feasible/` | `recheck ramsey`; `scripts/compile_exports.sh ramsey_feasible` |

## The Encabulator run itself

| # | Claim | Label | Evidence | Re-check |
|---|---|---|---|---|
| E1 | 4,922 `tools/call` requests to riemann-encabulator 0.2.1, 0 errors, with the per-tool counts of §3 | transcript | `encabulator/transcripts/*.jsonl.gz` | `python3 scripts/count_calls.py` |
| E2 | All 686 exported Lean pairs compile at the manifest pins (Lean v4.33.0-rc2, Mathlib `51e6992e`); `EncabulatorConsumer.checked` uses only `propext`, `Classical.choice`, `Quot.sound` (§3) | Lean | `encabulator/lean/exports/*/*/compile.json`, `consumer.log` | `scripts/setup_mathlib.sh`; `scripts/compile_exports.sh` |
| E3 | Each committed Lean file is byte-identical to the server's `lean_export` output, contains no escape hatch, and states exactly the certified matrix or LP | Enc | records and exports | `recheck` |

What the Lean files prove, and what they do not, is spelled out in report §3.3: each is a theorem about an explicit
matrix. That the matrix is a given graph's system is checked by `recheck`, which regenerates the equations, not by Lean.
