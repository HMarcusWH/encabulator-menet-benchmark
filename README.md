# encabulator-menet-benchmark

A reproducibility benchmark and first extensions for two arXiv papers, run with the
[Riemann Encabulator](https://github.com/HMarcusWH/riemann-encabulator-2) MCP server, a SAT solver and Lean:

- **arXiv:2612.26226v1**: J. Menet, *The Vicinal Preorder Dictionary for Dani–Mainkar Graph Lie Algebras*.
- **arXiv:2611.26896v1**: Damnjanović, Furmanov, Maccarello, Menet, *On the cyclic and dihedral Ramsey numbers of
  separated caterpillars and nested matchings*.

Prepared by HMarcusWH, with Claude Code driving the Encabulator and the other tools. The full write-up is
[`report/REPORT.md`](report/REPORT.md); a single-page HTML version is `report/report.html`.
[`CLAIMS.md`](CLAIMS.md) lists every claim with its evidence, its files and the command that re-checks it.

## Results in one screen

- **Both papers reproduce.** Nothing we ran contradicts a stated result. Menet's Lean library builds with a clean
  axiom audit, and his script passes. An independent re-implementation agrees over Q, F_2, F_3 and F_(2^31−1) on
  all 208 graphs with ≤ 6 vertices. SAT agrees with Theorems 1.3 (k = 2), 1.4 and 1.5 of the Ramsey paper on
  every case that finished.
- **Extensions.**
  - Lie paper in characteristic 2 (Lean): GDer = QDer and the Comm/Cent characterizations hold over every field.
    Lean counterexamples over F_2 show the two places where `FieldNotTwo` is needed. The exact char-2 law
    dim QCent = dim Comm + #(degree-1 vertices) is checked on all 208 graphs.
  - Problem 5.1 with all orders equal to 4 (a short proof from a published theorem): an exact formula.
  - Problem 5.3 (certified): caterpillars do not always behave like stars. There are explicit "+1" exceptions,
    with a partial theorem and a proved necessary condition.
- **The Encabulator** made 4,922 tool calls with 0 errors. **686 Lean files exported by it compile** against its
  pinned Mathlib with standard axioms only. Its lattice tools independently recover the char-2 law, with explicit
  F_2 counterexamples. Its LP certificates show that counting is exactly tight in the 16 parity cases of
  Theorem 1.5.

## Evidence labels

| Label | Meaning |
|---|---|
| **Lean** | Checked by the Lean 4 kernel; axioms only `propext`, `Classical.choice`, `Quot.sound`. |
| **Cert** | Explicit object checked by checkers that share no code with the SAT encoder, plus a counting bound. |
| **SAT** | Lower bound from a witness re-checked by brute force; upper bound from an UNSAT answer of CaDiCaL 1.5.3 (pysat), with no DRAT proof saved. |
| **Comp** | Exhaustive exact computation from the definitions (our own code). |
| **Enc** | Certificate produced by an Encabulator tool and re-checked by our own integer arithmetic. |
| **Proof** | Written proof in the report; not machine-checked. |
| **Conj** | Conjecture supported only by the data shown. |

## Re-checking

Every certificate, in a few seconds, with the Python standard library only (no Encabulator, Lean or SAT solver):

```bash
python3 scripts/recheck_offline.py
```

It re-verifies the 428 Smith/rank/kernel certificates, the 550 functional certificates, the 136 LP certificates
and the 31 colourings. It regenerates each graph's equations with separately written code, so every certified matrix
is tied to its graph. It also checks that each committed Lean file is byte-identical to the server's `lean_export`
output and states the certified matrix.

The characteristic-free Lean extension, on top of Menet's library (fetched from arXiv and checked by SHA-256; needs
[elan](https://github.com/leanprover/elan)):

```bash
lie/lean/build.sh
```

The Encabulator's 686 exported Lean files, at the exact pins of their manifests (about 7 GB of Mathlib cache, then
about 4 s per file):

```bash
scripts/setup_mathlib.sh
```

```bash
scripts/compile_exports.sh
```

The call counts, from the JSON-RPC transcripts:

```bash
python3 scripts/count_calls.py
```

SAT and computation re-runs need `pip install -r requirements.txt`; the commands are in `lie/README.md`,
`ramsey/README.md` and `encabulator/README.md`.

## Layout

```
README.md, CLAIMS.md, requirements.txt
report/        REPORT.md, report.html, build_report.py
lie/           Lie-algebra paper
  lean/          AnyCharacteristic.lean + VerifyAnyChar.lean (extension), axiom audits, build.sh
  checker/       independent operator-space checker (exact arithmetic), A-block system generator
  results/       checker outputs, Menet's script output
ramsey/        Ramsey paper
  sat/           SAT encoder and run scripts
  certificates/  the 31 explicit colourings for Problem 5.3 and their generators
  results/       SAT logs and per-case results (Theorems 1.3-1.5, Problems 5.1-5.3)
encabulator/   everything the Encabulator produced
  results/       per-certificate JSON records (goal, proof, replay, export, re-checks)
  lean/exports/  686 exported Lean pairs with compile logs; lean/bridge/ the bridge modules (Apache-2.0)
  drivers/       MCP client and driver scripts
  transcripts/   gzipped JSON-RPC logs of all 4,922 calls
scripts/       recheck_offline.py, count_calls.py, fetch_menet_anc.sh (+ SHA-256 pins), setup_mathlib.sh, compile_exports.sh
```

## Pins

| What | Version |
|---|---|
| Encabulator | riemann-encabulator 0.2.1, commit `2892cf71cf63761d4708c6916f24db4555e79e42` |
| Lean for the Encabulator exports | `leanprover/lean4:v4.33.0-rc2` (commit `d8b18978322de05a8f3dba51ef03cf5461676c17`) |
| Mathlib for the exports | `51e6992efd06126df61a496bebf8f49482a4e129` |
| Lean for Menet's library and the extension | `leanprover/lean4:v4.36.0` (Menet's pin; also checked on 4.35.0) |
| Menet's ancillary files | arXiv:2612.26226v1 `anc/`, SHA-256 in `scripts/menet_anc.sha256` |
| SAT | python-sat 1.9.dev27 (CaDiCaL 1.5.3) |

## Not included

- Menet's Lean library, his script and both papers' sources. They are the authors' work: `scripts/fetch_menet_anc.sh`
  downloads the ancillary files from arXiv and checks every file against the pinned hashes.
- Mathlib and Lean build products (`.olean`).
- DRAT proofs for the UNSAT answers. Saving and checking them is the first item of "Suggested next steps" in the
  report.

## Status

- The Theorem 1.3, k = 3 SAT sample (`ramsey/results/k3_*.jsonl`) was still running when this was committed; see
  report §2.1 for the numbers at that time. Undecided cases are listed there, not counted as confirmations.

## Licence

Apache License 2.0; see `LICENSE`. This covers the repository's own content. Menet's files, which
`scripts/fetch_menet_anc.sh` downloads from arXiv, are not part of the repository and are not covered. The bridge
modules in `encabulator/lean/bridge/` come from the Encabulator repository under the same licence, with its
`NOTICE` alongside them.
