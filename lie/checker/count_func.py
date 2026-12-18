import sys; from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from lie_systems import *
tot = {}
for nmax in (4, 5):
    t = 0
    for name, nv, edges in graphs_upto(nmax):
        I = invariants(nv, edges)
        vic = set(I['vic']); iso = set(I['iso'])
        der = nv * nv - len(vic)
        q = sum(1 for w in range(nv) for u in range(nv) if w != u and w not in iso) + len(edges)
        t += der + 3 * q
    print(nmax, t)
