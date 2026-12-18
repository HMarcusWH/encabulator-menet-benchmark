import sys, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import nested_matching, solve_tl, check_colouring
g = [(*nested_matching(4), 'nest')] * 8
for n in (12, 13):
    t = time.time(); st, col = solve_tl(n, g, 'cyc', 1500)
    ok = check_colouring(n, col, g, 'cyc') if st == 'SAT' else None
    print('M4 x 8 n=', n, st, ok, f'{time.time()-t:.0f}s', flush=True)
