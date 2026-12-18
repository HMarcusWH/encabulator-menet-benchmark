import sys, json, time
from pathlib import Path as _Path
ROOT = _Path(__file__).resolve().parents[2]  # repository root
sys.path[:0] = [str(ROOT / d) for d in ('lie/checker', 'ramsey/sat', 'ramsey/certificates', 'encabulator/drivers')]
from enc import Enc
e = Enc()
M = [[2], [1]]; b = ["0", "1"]          # rows: 2*A[w][u] = 0 (QCent diagonal pair), A[w][u] = 1
sysargs = {"variables": 1, "matrix": {"type": "matrix", "rows": 2, "columns": 1, "entries": [["2"], ["1"]]},
           "rhs": {"type": "vector", "length": 2, "entries": b}}
t = time.time()
g = e.call("build_goal", {"expression": {"predicate": "linearSystemInconsistent", "arguments": {"system": sysargs}}})
print("build_goal", round(time.time()-t, 2), json.dumps(g)[:600]); t = time.time()
goal = g["result"]["goal"]
p = e.call("plan_proof", {"family": "linear-inconsistency", "problem": {"system": {"variables": 1, "matrix": [["2"], ["1"]], "rhs": b}}, "goal": goal})
print("plan_proof", round(time.time()-t, 2), json.dumps(p)[:900]); t = time.time()
proof = p["result"].get("proof")
v = e.call("verify_proof", {"proof": proof, "goal": goal})
print("verify_proof", round(time.time()-t, 2), json.dumps(v)[:400]); t = time.time()
x = e.call("lean_export", {"proof": proof, "goal": goal})
print("lean_export", round(time.time()-t, 2), json.dumps(x)[:300])
json.dump({"goal": g, "plan": p, "verify": v, "export": x}, open(f'{ROOT}/encabulator/results/early/pilot_lean.json', 'w'), indent=1)
e.close()
