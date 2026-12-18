"""Where counting alone cannot prove Theorem 1.5 (a odd, b = 0 mod 4), certify that the counting LP is FEASIBLE
at N = R(S_a, M_b): an explicit nonnegative edge budget meets every cap, so the parity argument is necessary.
planLinearProgram (domain_call) proposes a point; build_goal(linearProgramOptimal, objective 0) -> plan_proof ->
verify_proof -> lean_export.  The Lean statement includes that the point is feasible."""
import sys, json
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
OUT = f'{ROOT}/encabulator/results/ramsey/lp_feasible'
import os; os.makedirs(OUT, exist_ok=True)
E = Enc(); res = []
S = lambda v: [str(x) for x in v]
for a in (3, 5, 7, 9):
    for b in (4, 8, 12, 16):
        R = (a - 2) + (b - 2) + 1
        caps = [((a - 2) * R) // 2, R * (b // 2 - 1)]
        A = [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 0, 0]]; rhs = caps + [R * (R - 1) // 2]
        prob = {'objective': S([0] * 4), 'constraints': [S(r) for r in A], 'rhs': S(rhs)}
        pl = E.call('domain_call', {'domain': 'linear-program', 'operation': 'planLinearProgram', 'args': [prob]})['result']['result']
        x = pl['witness']['primal']
        typed = {'problem': {'objective': {'type': 'vector', 'length': 4, 'entries': S([0] * 4)},
                             'constraints': {'type': 'matrix', 'rows': 3, 'columns': 4, 'entries': [S(r) for r in A]},
                             'rhs': {'type': 'vector', 'length': 3, 'entries': S(rhs)}},
                 'point': {'type': 'vector', 'length': 4, 'entries': x}, 'value': '0'}
        goal = E.call('build_goal', {'expression': {'predicate': 'linearProgramOptimal', 'arguments': typed}})['result']['goal']
        plan = E.call('plan_proof', {'family': 'linear-program', 'problem': prob, 'goal': goal})['result']
        rec = {'tag': f'thm15_S{a}_M{b}_N{R}_counting_feasible', 'caps': caps, 'C2': rhs[2], 'point': x,
               'meaning': f'at N={R}: x_red={x[0]} <= {caps[0]}, x_blue={x[1]} <= {caps[1]}, x_red+x_blue = {rhs[2]}; counting cannot exclude N={R}',
               'planner': pl, 'goal': goal, 'plan': plan}
        if plan.get('status') == 'established':
            rec['verify'] = E.call('verify_proof', {'proof': plan['proof'], 'goal': goal})['result']
            ex = E.call('lean_export', {'proof': plan['proof'], 'goal': goal})
            rec['export'] = ex['result'] if not ex['isError'] else ex
        rec['established'] = plan.get('status') == 'established' and rec.get('verify', {}).get('status') == 'established'
        rec['recheck'] = all(int(v) >= 0 for v in x) and all(sum(A[i][j] * int(x[j]) for j in range(4)) == rhs[i] for i in range(3))
        json.dump(rec, open(f"{OUT}/{rec['tag']}.json", 'w'))
        res.append((rec['tag'], rec['established'], rec['recheck'], 'export' in rec and 'files' in rec['export']))
        print(res[-1], rec['meaning'], flush=True)
E.close()
