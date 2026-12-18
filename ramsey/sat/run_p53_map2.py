"""For a odd, b = 0 mod 4: R_cyc(H, M_b) is base+1 or base+2 (counting); it is base+2 iff K_{base+1}
has an avoiding colouring. Record which caterpillars H do, with verified witnesses."""
import sys, json, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from ramsey_sat import *
from cert_p53 import embeds_lemma23
TO = float(sys.argv[1])
rows = []; t0 = time.time()
for a, b in [(5,16),(7,12),(9,4),(9,8)]:
    base = a - 2 + b - 2
    seen = {}
    for w, (aa, E) in separated_caterpillars(a).items():
        seen.setdefault(frozenset(patterns(E, a, 'cyc')), (w, E))
    for group in ('cyc', 'dih'):
        if group == 'dih':
            seen_d = {}
            for w, (aa, E) in separated_caterpillars(a).items():
                seen_d.setdefault(frozenset(patterns(E, a, 'dih')), (w, E))
            reps = sorted(seen_d.values())
        else:
            reps = sorted(seen.values())
        for w, E in reps:
            if set(w) <= {'U'} or set(w) <= {'V'}: continue  # stars: covered by Thm 1.5
            graphs = [(a, E, 'cat'), (*nested_matching(b), 'nest')]
            st, col = solve_tl(base + 1, graphs, group, TO)
            ok = None
            if st == 'SAT':
                ok = check_colouring(base + 1, col, graphs, group)
                if group == 'cyc':
                    G0 = {e for e, c in col.items() if c == 0}; G1 = {e for e, c in col.items() if c == 1}
                    ok = ok and not embeds_lemma23(E, a, G0, base + 1, 'cyc') and not embeds_lemma23(nested_matching(b)[1], b, G1, base + 1, 'cyc')
            R = (base + 2) if (st == 'SAT' and ok) else ((base + 1) if st == 'UNSAT' else None)
            degs = [0]*a
            for x, y in E: degs[x] += 1; degs[y] += 1
            rows.append(dict(a=a, b=b, group=group, cat=w, maxdeg=max(degs), R=R, status=st, verified=ok))
            print(group, a, b, w or '-', 'maxdeg', max(degs), 'R=', R, st, ok, f'{time.time()-t0:.0f}s', flush=True)
json.dump(rows, open(f'{ROOT}/ramsey/results/p53_map2.json', 'w'))
