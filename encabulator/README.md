# Encabulator drill outputs

Server: riemann-encabulator 0.2.1 (repository HMarcusWH/riemann-encabulator-2, commit
`2892cf71cf63761d4708c6916f24db4555e79e42`), called over MCP stdio by `drivers/enc.py`. Every request and
response is in `transcripts/*.jsonl.gz`; `python3 scripts/count_calls.py` (from the repository root) recounts
them: 4,922 `tools/call` requests, 0 errors. Totals quoted in the report: `results/drill_analysis.json`
(regenerate with `python3 encabulator/drivers/analyze_drill.py`).

## Lie paper (arXiv:2612.26226)

| Path | Contents |
|---|---|
| `results/lie/summary.json` | 52 graphs (all with ≤ 5 vertices) × {Der, QCent, Comm, Cent} A-block: dimensions from Smith forms over Q, F2, F3, F5; independent mod-p ranks; Menet's closed forms; torsion; functional and basis results |
| `results/lie/components/<graph>_<op>_b<k>.json` | each block-diagonal batch of system components: matrix, row labels, `core_linear` and `lattice_smith` responses, our re-checks |
| `results/lie/functionals/<graph>_<op>_f<k>.json` | one forced functional (graphs with ≤ 4 vertices): claim, variables, row labels, goal, `plan_proof`, `verify_proof`, `lean_export`, integer row-lattice solve, mod-2 counterexample if not characteristic-free |
| `lean/exports/lie/<id>/` | that functional's two Lean files exactly as exported, the compile logs with `#print axioms`, `compile.json` |
| `results/connectivity/connectivity_vs_centroid.json` | spanning-tree / cut certificates vs the Cent A-block dimension (33 graphs) |
| `results/families/` | dimension sequences, fitted laws and forecasts vs Menet; `Recurrence.lean`, the kernel-checked recurrence proof for the matrix model |
| `results/homology/chevalley_eilenberg.json` | integral Lie-ring homology of n_G for K2, K2+K1, P3, K2+2K1 |

Graph names `atlas<k>` are indices into the graph atlas of Read and Wilson as numbered by
`networkx.graph_atlas_g()`; each record also lists the vertex count and edges.

## Ramsey paper (arXiv:2611.26896)

| Path | Contents |
|---|---|
| `results/ramsey/lp/*.json` | 120 LP-infeasibility records: counting steps of Thm 1.3, Thm 1.5, the Problem 5.3 "+1" bound, and step (i) of the Proposition in the report |
| `results/ramsey/lp_feasible/*.json` | 16 LP-feasibility records: counting is exactly tight in the parity cases of Thm 1.5 |
| `results/ramsey/summary.json` | index of the 136 cases |
| `lean/exports/ramsey/`, `lean/exports/ramsey_feasible/` | the compiled Lean files and logs |

## Other

- `results/early/`: the first, smaller Encabulator session (QCent Hermite/Smith table, first LP checks, the pilot export).
- `results/examples/`, `results/domain_catalog.json`, `results/example_lean_export.json`: sample responses of each tool used, kept for reference.
- `lean/exports/pilot/qcent_leaf_2x/`: the first exported pair (the system 2x = 0, x = 1 of a QCent leaf entry), compiled before the full run; its record is `results/early/pilot_lean.json`.
- `lean/bridge/`: the three bridge modules the exports import, copied from the Encabulator repository
  (`companions/proof-runtime/lean/`, same commit) under its Apache-2.0 licence (`lean/bridge/LICENSE`, `lean/bridge/NOTICE`).

## Re-running

- Without the Encabulator: `python3 scripts/recheck_offline.py` re-checks every certificate here.
- Lean: `scripts/setup_mathlib.sh`, then `scripts/compile_exports.sh` (Lean v4.33.0-rc2, Mathlib
  `51e6992efd06126df61a496bebf8f49482a4e129`, as pinned in each export manifest; the server itself reports
  `kernel_checked: false` for these files).
- With the Encabulator: install it, set `ENCABULATOR_PYTHON` to the Python of its environment, and run the
  drivers in `drivers/` (for example `python3 encabulator/drivers/enc_drill_lie.py`). They overwrite the
  records in `results/` and append to `transcripts/mcp_transcript.jsonl` (set `ENC_TRANSCRIPT` to change that).
  `drivers/lean_compile_export.sh` and `drivers/compile_all.sh` are the original compile helpers; they need
  `MATHLIB_DIR` and `BRIDGE_OUT`.
