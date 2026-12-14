"""Reach the verified quote via normal constructor + initial LP deposit on Anvil."""
from pathlib import Path
import sys
import json

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/"curve"))
import bench

if not __debug__:
    raise RuntimeError("Assertions required")
get = bench.bytecode
record = {}
def run(label, y, dx, d, v, q):
    record[label] = {}
    for role in ["baseline","candidate"]:
        def bytecode(k):
            if k in ("init","runtime"):
                ext = "creation" if k=="init" else "runtime"
                return (here/("curve."+ext+".hex")).read_text().strip()
            return get(k)
        bench.bytecode = bytecode
        with bench.anvil("--steps-tracing") as node:
            pool, coins, lp, _ = bench.setup(node,role)
            reserves = [y * bench.UNIT[0], 10**12, 10**12]
            node.tx(pool,bench.data("add_liquidity(uint256[3],uint256)", *reserves,0))
            assert bench.observe(node,pool,coins,lp)["reserves"] == reserves
            payload = bench.data("get_dy(int128,int128,uint256)",1,0,dx*10**6)
            result = int(node.call(pool,payload),16)
            assert result == q
            sample = {"calldata":payload,"reserves":reserves,"result":result}
            if role == "candidate":
                tx = node.tx(pool,payload)
                trace = node.rpc("debug_traceTransaction",tx["transactionHash"],
                                 {"disableStorage":True,"disableMemory":True})
                watch = [(op["pc"],int(op["stack"][-1],16)) for op in trace["structLogs"]
                         if op["pc"] in (6562,7694)]
                assert watch == [(6562,d),(7694,v)]
                sample["observations"] = watch
            record[label][role] = sample
            print(label,role,result)
run("balanced",1000000,9190,3*10**24,990810042210314007019906,9186281806570118582901)
run("skew",1000467,11994,3000466999963679419260000,988473069080510167992715,11989133347122036074482)
(here/"quote.json").write_text(json.dumps(record,indent=2)+"\n")
