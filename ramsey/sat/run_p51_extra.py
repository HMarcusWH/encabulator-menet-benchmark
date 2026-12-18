import sys, json, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import *
TO = float(sys.argv[1])
M = lambda b: (*nested_matching(b), 'nest')
OUT = f'{ROOT}/ramsey/results/ramsey_p51_extra.json'
rows = []
t0 = time.time()
cases = [(4,)*6, (4,4,12), (4,4,4,8), (4,4,6,6), (4,4,4,4,6), (4,)*7, (4,4,4,6,6)]
for bs in cases:
    status = {}
    def st(n):
        if n not in status:
            s_, col = solve_tl(n, [M(b) for b in bs], 'cyc', TO)
            if s_ == 'SAT':
                s_ = 'SAT-verified' if check_colouring(n, col, [M(b) for b in bs], 'cyc') else 'SAT-CHECK-FAILED'
            status[n] = s_
        return status[n]
    base = sum(b - 2 for b in bs)
    n = base + 1
    while n - 1 >= 1 and st(n - 1) == 'UNSAT':
        n -= 1
    while st(n) == 'SAT-verified':
        n += 1
    R = n if st(n) == 'UNSAT' else None
    rows.append(dict(nests=list(bs), base=base, R=R, status=status))
    print(bs, 'base', base, 'R', R, status, f'{time.time()-t0:.0f}s', flush=True)
    json.dump(rows, open(OUT, 'w'))
