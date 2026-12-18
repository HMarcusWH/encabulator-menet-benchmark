# Lie-algebra paper: arXiv:2612.26226 (Menet)

## `lean/`: the characteristic-free extension

`GraphLie/AnyCharacteristic.lean` (715 lines, 11 audited declarations) and `GraphLie/VerifyAnyChar.lean` (its
axiom audit) extend Menet's `GraphLie` library. Menet's files are not copied here; `lean/build.sh` downloads them
from arXiv, checks them against `scripts/menet_anc.sha256`, adds the two files and one import line to
`GraphLie.lean`, runs `lake build` on Menet's toolchain (v4.36.0, no Mathlib) and prints both axiom audits.

```bash
lie/lean/build.sh
```

Expected audits: `lean/axioms/verify_axioms.txt` (Menet's 35 declarations, Lean v4.36.0),
`lean/axioms/verify_axioms_lean435.txt` (the same on Lean 4.35.0) and `lean/axioms/verify_anychar_axioms.txt`
(the extension). Every declaration uses only `propext`, `Classical.choice` and `Quot.sound`, or fewer.

## `checker/`: independent re-implementation (exact arithmetic)

- `lie_ops.py` computes Der, QDer, GDer, Cent, QCent, Comm and the biderivation spaces of n_G directly from their
  defining identities, over Q (fractions) or F_p, and compares them with Menet's closed forms.
  `run_lie.py MAXN PRIMES [MAXN_BIDER]` drives it over the graph atlas (needs `networkx`):

```bash
python3 lie/checker/run_lie.py 6 0 5
```

```bash
python3 lie/checker/run_lie.py 6 2,3,2147483647 5
```

  These wrote `results/lie_ops_n6_p0.json` and `results/lie_ops_n6_p2-3-2147483647.json`, logs
  `results/lie_run_Q.log` and `results/lie_run_modp.log`: 0 mismatches in characteristic ≠ 2. The records also
  hold the characteristic-2 values behind the law dim QCent = dim Comm + #(degree-1 vertices).
- `lie_systems.py` writes the integer A-block systems that the Encabulator drill certifies.
- `qcent_ablock.py` is the quasi-centroid A-block matrix with its own Smith invariants (results/qcent_ablock.json),
  the input of the first Encabulator session.
- `count_func.py` counts the forced functionals per graph size.

`results/menet_verify_output.txt` is the output of Menet's own `verify_dimensions.py` (`ALL CHECKS PASSED`).
