"""Theorem 1.3, k = 3, orders 2..5: the same random sample as run_ramsey_verify2.py (seed 1), logged per case.
usage: run_k3.py GROUP TL   (writes ramsey/results/k3_GROUP.jsonl, one line per case, as each finishes)"""
import sys, json, time, itertools, random
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import *
from run_ramsey_verify2_lib import burr_roberts, cat_classes, ramsey_tl

group, TL = sys.argv[1], float(sys.argv[2])
random.seed(1)
plan = []
for g in ('cyc', 'dih'):
    cl = {a: cat_classes(a, g) for a in range(2, 6)}
    for orders in itertools.combinations_with_replacement(range(2, 6), 3):
        allc = list(itertools.product(*[cl[a] for a in orders]))
        for pick in random.sample(allc, min(6, len(allc))):
            plan.append((g, orders, pick))
out = open(f'{ROOT}/ramsey/results/k3_{group}.jsonl', 'a')
t0 = time.time()
for g, orders, pick in plan:
    if g != group:
        continue
    pred = burr_roberts(list(orders))
    t = time.time()
    got, ok = ramsey_tl([h for _, h in pick], g, pred, TL)
    out.write(json.dumps(dict(group=g, orders=list(orders), H=[w for w, _ in pick], pred=pred, R=got, witness_ok=ok,
                              seconds=round(time.time() - t, 1))) + '\n'); out.flush()
print('done', time.time() - t0)
