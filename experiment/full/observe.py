"""Reach the verified quote via normal constructor + initial LP deposit on Anvil."""
from pathlib import Path
import sys
import json
from math import isqrt

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/"curve"))
import bench

if not __debug__:
    raise RuntimeError("Assertions required")
get = bench.bytecode
record = {}

def deviations(reserves, i, j, dx, d, v):
    """Ceil of the exact coordinate error in millionths of a normalized unit."""
    x, y, z = (reserves[k] * (10**18 // bench.UNIT[k]) for k in (i,j,3-i-j))
    scale = 10**6
    def measure(x, y):
        # Solve A*r^2 + B*r = d^4. Verify both endpoints using integer arithmetic.
        ann = bench.A * 3
        a = 27*x*z*ann
        b = 27*x*z*(ann*(x+z)+d-ann*d)
        lo = (isqrt((b*b + 4*a*d**4)*scale**2)-b*scale)//(2*a)
        def residual(r):
            return r*(a*r+b*scale)-d**4*scale**2
        assert 0 <= lo and residual(lo) <= 0 < residual(lo+1)
        hi = lo + (residual(lo) != 0)
        return max(y*scale-lo,hi-y*scale)
    return [measure(x,y),measure(x+dx*(10**18//bench.UNIT[i]),v)]

def trace_quote(node,pool,data):
    tx = node.tx(pool,data)
    trace = node.rpc("debug_traceTransaction",tx["transactionHash"],
                     {"disableStorage":True,"disableMemory":True})
    watch = [(op["pc"],int(op["stack"][-1],16)) for op in trace["structLogs"]
             if op["pc"] in (6562,7190,19173,7694)]
    assert [pc for pc, _ in watch] == [6562,7190,19173,7694]
    return watch

def bytecode(k):
    if k in ("init","runtime"):
        ext = "creation" if k=="init" else "runtime"
        return (here/("curve."+ext+".hex")).read_text().strip()
    return get(k)

def run(label, y, dx, d, v, q, usdc=10**12, usdt=10**12):
    record[label] = {}
    for role in ["baseline","candidate"]:
        bench.bytecode = bytecode
        with bench.anvil("--steps-tracing") as node:
            pool, coins, lp, _ = bench.setup(node,role)
            reserves = [y * bench.UNIT[0], usdc, usdt]
            node.tx(pool,bench.data("add_liquidity(uint256[3],uint256)", *reserves,0))
            assert bench.observe(node,pool,coins,lp)["reserves"] == reserves
            payload = bench.data("get_dy(int128,int128,uint256)",1,0,dx*10**6)
            result = int(node.call(pool,payload),16)
            assert result == q
            sample = {"calldata":payload,"reserves":reserves,"result":result}
            if role == "candidate":
                watch = trace_quote(node,pool,payload)
                assert watch == [(6562,d),(7190,255),(19173,0),(7694,v)]
                sample["observations"] = watch
                sample["errorMicroUnits"] = deviations(reserves,1,0,dx*10**6,d,v)
            record[label][role] = sample
            print(label,role,result)
run("balanced",1000000,9190,3*10**24,990810042210314007019906,9186281806570118582901)
run("skew",1000467,11994,3000466999963679419260000,988473069080510167992715,11989133347122036074482)
run("relative",1000000,10000,333790284580098692561896,953959432372518518631264,
    46022151400430488776188,usdc=10**11,usdt=10**6)
record["rejection"] = {}
for role in ("baseline","candidate"):
    with bench.anvil("--steps-tracing") as node:
        pool, coins, lp, _ = bench.setup(node,role)
        reserves = [10**18,10**11,1]
        node.tx(pool,bench.data("add_liquidity(uint256[3],uint256)", *reserves,0))
        before = bench.observe(node,pool,coins,lp)
        assert before["reserves"] == reserves
        payload = bench.data("get_dy(int128,int128,uint256)",1,0,10**10)
        result = node.call(pool,payload)
        sample = {"calldata":payload,"reserves":reserves,"result":result}
        if role == "candidate":
            assert result == {"revert":"0x"}, result
            tx = node.tx(pool,bench.data("exchange(int128,int128,uint256,uint256)",1,0,10**10,0),success=False)
            assert bench.observe(node,pool,coins,lp) == before
            trace = node.rpc("debug_traceTransaction",tx["transactionHash"],
                            {"disableStorage":True,"disableMemory":True})
            watch = [op["pc"] for op in trace["structLogs"] if op["pc"] in (7190,19173,19169)]
            assert watch == [7190,19173,19169], watch
            sample.update({"exchangeRollback": True, "observations": watch})
        else:
            assert int(result,16)==173633081791397513, result
            # Values from the PC 0 proof in Reject.lean for the unmodified IR.
            sample["errorMicroUnits"] = deviations(reserves,1,0,10**10,
                200521962036052966570,826297437183475877)
        record["rejection"][role] = sample
        print("rejection",role,result)
# Each view is called against the same deposited state within its scenario.
record["series"] = []
for state in ((1,1,1), (1000000,1000000,1000000), (300000,1000000,2200000),
              (1000,1000000,5000000), (1000000,50000,1000)):
    reserves = [a*b for a,b in zip(state,bench.UNIT)]
    with bench.anvil("--steps-tracing") as node:
        pool, coins, lp, _ = bench.setup(node,"candidate")
        node.tx(pool, bench.data("add_liquidity(uint256[3],uint256)",*reserves,0))
        cases = 0
        worst = [0,0]
        over_one = 0
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                for dx in (bench.UNIT[i]//10**6, bench.UNIT[i]//1000, bench.UNIT[i], 7*bench.UNIT[i],
                           999*bench.UNIT[i], 123457*bench.UNIT[i], 750000*bench.UNIT[i]):
                    if dx > 2*sum(state)*bench.UNIT[i]:
                        continue
                    exact = bench.quote(reserves,bench.A,bench.FEE,bench.ADMIN_FEE,i,j,dx)
                    data = bench.data("get_dy(int128,int128,uint256)",i,j,dx)
                    result = node.call(pool,data)
                    assert isinstance(result,str) and int(result,16)==exact["quote"], (state,i,j,dx,result,exact)
                    watch = trace_quote(node,pool,data)
                    err = deviations(reserves,i,j,dx,watch[0][1],watch[-1][1])
                    worst = [max(a,b) for a,b in zip(worst,err)]
                    over_one += max(err) > 10**6
                    cases += 1
        record["series"].append({"reserves": reserves, "quotes":cases,
            "maxErrorMicroUnits":worst, "overOne":over_one})
        print("checked quotes",state,cases,worst,over_one)
(here/"quote.json").write_text(json.dumps(record,indent=2)+"\n")
