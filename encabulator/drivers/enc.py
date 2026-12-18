"""Minimal MCP stdio client for the installed Encabulator server.

Every call is a genuine JSON-RPC tools/call over stdio; each request and
response is appended to a JSONL transcript so results can be audited.
"""
import json, subprocess, sys, os, time

# Python of an environment where the riemann-encabulator MCP server is installed
SERVER = [os.environ.get("ENCABULATOR_PYTHON", "python3"), "-IB", "-m", "encabulator_mcp"]
TRANSCRIPT = os.environ.get("ENC_TRANSCRIPT", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "transcripts", "mcp_transcript.jsonl"))

class Enc:
    def __init__(self):
        self.p = subprocess.Popen(SERVER, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.DEVNULL, text=True, bufsize=1,
                                  cwd="/tmp")
        self.i = 0
        r = self._rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {},
                                     "clientInfo": {"name": "audit-client", "version": "0"}})
        self.server_info = r
        self._send({"jsonrpc": "2.0", "method": "notifications/initialized"})

    def _send(self, msg):
        self.p.stdin.write(json.dumps(msg) + "\n"); self.p.stdin.flush()

    def _rpc(self, method, params):
        self.i += 1
        msg = {"jsonrpc": "2.0", "id": self.i, "method": method, "params": params}
        self._send(msg)
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError("server closed")
            resp = json.loads(line)
            if resp.get("id") == self.i:
                break
        with open(TRANSCRIPT, "a") as f:
            f.write(json.dumps({"t": time.time(), "request": msg, "response": resp}) + "\n")
        if "error" in resp:
            raise RuntimeError(resp["error"])
        return resp["result"]

    def tools(self):
        return self._rpc("tools/list", {})["tools"]

    def call(self, name, args):
        r = self._rpc("tools/call", {"name": name, "arguments": args})
        sc = r.get("structuredContent")
        if sc is None:
            txt = "".join(c.get("text", "") for c in r.get("content", []))
            try: sc = json.loads(txt)
            except Exception: sc = txt
        return {"isError": r.get("isError", False), "result": sc}

    def read(self, uri):
        return self._rpc("resources/read", {"uri": uri})

    def close(self):
        try: self.p.stdin.close(); self.p.wait(timeout=10)
        except Exception: self.p.kill()

if __name__ == "__main__":
    e = Enc()
    if sys.argv[1] == "list":
        for t in e.tools():
            print(t["name"], "::", (t.get("description") or "")[:150].replace("\n", " "))
    elif sys.argv[1] == "schema":
        for t in e.tools():
            if t["name"] == sys.argv[2]:
                print(json.dumps(t, indent=1))
    else:
        print(json.dumps(e.call(sys.argv[1], json.loads(sys.argv[2])), indent=1)[:20000])
    e.close()
