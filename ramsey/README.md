# Ramsey paper: arXiv:2611.26896 (Damnjanović, Furmanov, Maccarello, Menet)

The paper has no ancillary files. Everything here is our own encoding. Requirements: `python-sat` (CaDiCaL 1.5.3)
and `networkx`; see `requirements.txt`. Each SAT call has a wall-clock limit and runs in a forked process.

## `sat/`

`ramsey_sat.py` is the encoder of Γ_cyc- and Γ_dih-embeddability (all rotations, plus reflections in the
dihedral case) and the brute-force colouring checker. Every lower bound below comes from a SAT witness that the
checker re-verifies; every upper bound is an UNSAT answer (no DRAT proof saved).

| Script | Question | Output in `results/` |
|---|---|---|
| `run_ramsey_verify.py` | Theorem 1.3, k = 2, orders 2–6 | `ramsey_verify.log` (summary lines only: the run was stopped after these parts, before its JSON was written) |
| `run_ramsey_verify2.py 6 300` | Theorems 1.4 and 1.5 | `ramsey_verify2.json` (per case), `ramsey_verify2.log` |
| `run_k3.py cyc 300`, `run_k3.py dih 300` | Theorem 1.3, k = 3: the same random sample (seed 1), one JSON line per finished case | `k3_cyc.jsonl`, `k3_dih.jsonl` |
| `run_ramsey_explore.py p51\|p52\|p53 [TL]`, `run_p51_extra.py TL`, `run_p51_probe.py TL`, `run_m4x8.py` | Problems 5.1–5.3 | `ramsey_explore_*.json`, `ramsey_p51_*.json`, `explore_*.log`, `m4x8.log` |
| `run_p53_map.py TL`, `run_p53_map2.py TL` | Problem 5.3: which caterpillar classes beat the star value | `p53_map.log`, `p53_map2.json`, `p53_map2.log` |

Note on `ramsey_verify2.log`: its last line, `Thm 1.3 k=3 cyc: done 3522.8s, bad=11`, is from a first k = 3 run
whose per-case results were never written. `bad` there counts every case that was not confirmed, timeouts included,
cumulatively with the one undecided Theorem 1.5 case. That run was replaced by `run_k3.py`, which logs each case.
The report quotes only the logged run.

## `certificates/`: the 31 explicit colourings (Problem 5.3)

`cert_p53.py` (a = 7, b = 8) and `cert_general.py a b group word [word ...]` (the other cases) search for a
colouring of K_{a+b−3} with no Γ-copy of the caterpillar in red and none of M_b in blue, then re-check it with two
checkers that share no code with the SAT encoder: (A) backtracking over injective homomorphisms with the literal
"increasing up to rotation (and reflection)" test, (B) the criterion of Lemma 2.3. The upper bound a + b − 2 is the
paper's counting argument. Runs used:

```bash
python3 ramsey/certificates/cert_p53.py
```

```bash
python3 ramsey/certificates/cert_general.py 5 12 cyc UUV UVU VUU
```

```bash
python3 ramsey/certificates/cert_general.py 5 16 cyc UUV UVU VUU
```

```bash
python3 ramsey/certificates/cert_general.py 7 12 cyc UUUUV UUUVU UUUVV UUVUU UUVUV UUVVU UVUUU UVUUV UVUVU UVVUU UVVVU VUUUU VUUVU VUVUU VVUUU
```

```bash
python3 ramsey/certificates/cert_general.py 5 12 dih UVU
```

```bash
python3 ramsey/certificates/cert_general.py 5 16 dih UVU
```

`python3 scripts/recheck_offline.py colourings` checks all 31 colourings again with a third, separately written
checker and the standard library only, together with the paper's counting bound and the necessary condition
(Proposition in report §2.4).
