"""Real Encabulator recurrence calls on Ramsey sequences, judged against SAT data and FJVW."""
import sys, json, math
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
e = Enc()
def chi(n): return n - math.isqrt(8*n+1) // 2 + (0 if False else 0) if False else n - int((math.isqrt(8*n + 1) - 1) // 2)
# chi(D_n) = n - floor(sqrt(2n+1/4) - 1/2) = n - floor((sqrt(8n+1)-1)/2)  [FJVW, arXiv:1804.01057]
def R_fjvw(l):
    n = 1
    while chi(n) <= l: n += 1
    return n
out = {}
sat = {1: 4, 2: 5, 3: 7, 4: 8, 5: 9, 6: 11, 7: 12}   # SAT-exact values (l=1 trivial)
fj = {l: R_fjvw(l) for l in range(1, 16)}
out['fjvw'] = fj; out['sat'] = sat
print('FJVW', fj); print('SAT ', sat, 'agree:', all(fj[l] == v for l, v in sat.items()))
for k in (6, 7):
    terms = [str(sat[l]) for l in range(1, k + 1)]
    r = e.call('fit_recurrence', {'terms': terms})
    out[f'fit_M4_first{k}'] = r
    print(f'fit on l=1..{k}:', json.dumps(r['result'])[:600])
    res = r['result']
    coeffs = res.get('coefficients') or (res.get('law') or {}).get('coefficients')
    if coeffs:
        order = len(coeffs)
        f = e.call('forecast_recurrence', {'coefficients': coeffs, 'seed': terms[-order:], 'steps': 6})
        out[f'forecast_M4_first{k}'] = f
        print('  forecast l=%d..%d:' % (k + 1, k + 6), f['result'].get('terms') or f['result'], ' FJVW:', [fj[l] for l in range(k + 1, k + 7)])
# (4,4,b): b = 2,4,...,12 -> 5,7,9,11,13,15 ; fit on b<=8, forecast b=10,12 (both SAT-exact)
terms = ['5', '7', '9', '11']
r = e.call('fit_recurrence', {'terms': terms}); out['fit_44b'] = r
print('fit (4,4,b) b<=8:', json.dumps(r['result'])[:400])
res = r['result']; coeffs = res.get('coefficients') or (res.get('law') or {}).get('coefficients')
if coeffs:
    f = e.call('forecast_recurrence', {'coefficients': coeffs, 'seed': terms[-len(coeffs):], 'steps': 2}); out['forecast_44b'] = f
    print('  forecast b=10,12:', f['result'], ' SAT: [13, 15]')
json.dump(out, open(f'{ROOT}/encabulator/results/early/enc_ramsey.json', 'w'), indent=1)
