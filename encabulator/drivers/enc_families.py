"""Dimension sequences along graph families, computed by the independent full checker (lie_ops, no closed forms),
handed to the Encabulator: fit_recurrence proposes a law, forecast_recurrence extrapolates, and lean_recurrence
proves the law for a 3x3 integer matrix model. The forecasts are compared with Menet's closed forms."""
import sys, json, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
from lie_ops import GraphLie, space_dims, predictions

OUT = f'{ROOT}/encabulator/results/families'
fam = {
    'path P_n': lambda n: [(i, i + 1) for i in range(n - 1)],
    'cycle C_n': lambda n: [(i, (i + 1) % n) for i in range(n)],
    'star K_{1,n-1}': lambda n: [(0, i) for i in range(1, n)],
    'complete K_n': lambda n: [(i, j) for i in range(n) for j in range(i + 1, n)],
}
rng = {'path P_n': range(4, 10), 'cycle C_n': range(5, 11), 'star K_{1,n-1}': range(3, 9), 'complete K_n': range(3, 7)}
E = Enc(); out = {}
for fname, f in fam.items():
    for op in ('Der', 'QCent'):
        ns = list(rng[fname]); seq = []; menet = []
        t = time.time()
        for n in ns:
            L = GraphLie(n, f(n))
            seq.append(space_dims(L, 0, which=(op,))[op])
            menet.append(predictions(L, 0)[0][op])
        fit = E.call('fit_recurrence', {'terms': [str(x) for x in seq]})
        rec = {'family': fname, 'op': op, 'n': ns, 'dims_checker': seq, 'dims_menet': menet, 'fit': fit}
        coeffs = None
        try:
            r = fit['result']; law = r.get('law') or r.get('recurrence') or r
            coeffs = law.get('coefficients') if isinstance(law, dict) else None
        except Exception:
            pass
        if coeffs:
            k = len(coeffs)
            fc = E.call('forecast_recurrence', {'coefficients': coeffs, 'seed': [str(x) for x in seq[-k:]], 'steps': 4})
            rec['forecast'] = fc
            n_next = list(range(ns[-1] + 1, ns[-1] + 5))
            rec['menet_next'] = [predictions(GraphLie(n, f(n)), 0)[0][op] for n in n_next]
        out[f'{fname} {op}'] = rec
        print(fname, op, seq, menet, json.dumps(fit)[:300], f'{time.time()-t:.1f}s', flush=True)
json.dump(out, open(OUT + '/families.json', 'w'), indent=1)
E.close()
