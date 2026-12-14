"""Standalone Anvil benchmark of the two bounded integer searches (not linked into 3pool)."""
from pathlib import Path
import json
import sys

from build import dup, sat, wide, push

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "curve"))
import bench

if not __debug__:
    raise RuntimeError("Assertions required")

CAP = 1 << 108
# Raw calldata words in order a,x,y,z,w. Return d,v in two words.
def arg(n):
    return [96, n * 32, 53]

def step(post):
    # Stack before midpoint: l,h,a,x,y,z or l,h,a,w,d,z.
    # At midpoint: m,l,h,a,x,y,z or m,l,h,a,w,d,z.
    op = [128,130,1,96,1,28]
    op += [dup(6 if post else 1),128,2,128] + wide
    # qlo,qhi,m,l,h,a,x,y,z. q=d^4. Use t=y before, t=m after.
    op += [dup(3 if post else 8),dup(9 if post else 4),dup(8),2]
    op += [dup(9),dup(3),1,dup(12),1,dup(9),2,dup(11 if post else 6),1] + sat
    op += [2,96,27,2,dup(10),dup(9),2] + wide
    # p<q, m,l,h,a,x,y,z. For the first search take the opposite branch.
    op += [131,130,16,130,133,20,132,131,16,2,1,145,80,80,145,80,80]
    return op

def generate():
    runtime, sites = [], {}
    def loop(post):
        runtime.extend([96,108,95,82])
        begin = len(runtime)
        runtime.append(91)
        sites["virtual" if post else "invariant"] = [len(runtime),len(step(post))]
        runtime.extend(step(post))
        if not post:
            runtime.append(21)
        # True -> keep [m,h]. False -> keep [l,m].
        loc = len(runtime)
        runtime.extend(push(loc+10)+[87,145,80]+push(loc+14)+[86,91,91,144,80,91])
        runtime.extend([96,1,95,81,3,128,95,82]+push(begin)+[87])
        runtime.extend([96,64 if post else 32,82]+[80]*5)

    # Check argument length, zero value and width before multiplication.
    rejects = []
    def reject():
        rejects.append(len(runtime))
        runtime.extend(push(0)+[87])
    runtime.extend([54,96,160,20,21])
    reject()
    runtime.append(52)
    reject()
    for i in range(5):
        runtime.extend(arg(i) + [96,24 if i == 0 else 108,28])
        reject()
    runtime.extend(arg(3)+arg(2)+arg(1)+arg(0)+[96,1,96,108,27,95])
    loop(False)
    runtime.extend(arg(3)+[96,32,81]+arg(4)+arg(0)+arg(2)+[95])
    loop(True)
    runtime.extend([96,64,96,32,243])
    for site in rejects:
        runtime[site:site+3] = push(len(runtime))
    runtime.extend([91,95,95,253])
    init = push(len(runtime))+[128,96,10,95,57,95,243]
    assert len(init) == 10
    return bytes(runtime),bytes(init+runtime),sites

def calculate(a,x,y,z,w):
    def p(t,v,d):
        return 27*t*v*z*max(0,a*(t+v+z)+d-a*d)
    def lower(ok,h):
        l = 0
        for _ in range(108):
            m = (l+h)//2
            if ok(m):
                l = m
            else:
                h = m
        return l
    d = lower(lambda t: t**4 <= p(x,y,t),CAP)
    v = lower(lambda t: p(w,t,d) < d**4,y)
    for t,u in [(x,y),(w,v)]:
        r = 4 + (u >> 60)
        assert p(t,max(0,u-r),d) <= d**4 <= p(t,u+r,d)
    assert 0 < d < CAP and v < y
    return d,v

def ideal_error(params, d, v):
    """Upper bound in millionths of a normalized unit, 18-decimal output.

    Enclose both real roots on a rational grid. Use the signed polynomial
    directly, with no truncation of its linear term and no floats.
    """
    a,x,y,z,w = params
    scale = 1 << 192
    def residual(t, r, D):
        return 27*t*r*z*scale*(a*(t+r+z*scale)-(a-1)*D)-D**4
    def last_true(pred):
        lo,hi = 0,CAP*scale
        assert pred(lo) and not pred(hi)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if pred(mid):
                lo = mid
            else:
                hi = mid
        return lo
    D = last_true(lambda t: residual(x*scale,y*scale,t) >= 0)
    assert d*scale <= D < (d+1)*scale
    # The post-trade root increases with D. Bound it at both endpoints.
    lo = last_true(lambda r: residual(w*scale,r,D) <= 0)
    hi = last_true(lambda r: residual(w*scale,r,D+1) <= 0)+1
    radius = 4+(y>>60)
    assert v*scale <= lo <= hi <= (v+1+radius)*scale
    base,fee = 10**10,bench.FEE
    gross = y-v-1
    paid = gross-fee*gross//base
    denom = scale*base
    err = max(abs(paid*denom-(base-fee)*(y*scale-s)) for s in (lo,hi))
    assert err <= (1+radius)*denom
    return (err*10**6+denom-1)//denom

def main():
    runtime,init,sites = generate()
    (HERE/"search.runtime.hex").write_text("0x"+runtime.hex()+"\n")
    report = {"bytes":len(runtime),"sites":sites,"fee":bench.FEE,"cases":[]}
    print("Search runtime",len(runtime),sites)
    with bench.anvil() as node:
        addr = node.deploy("0x"+init.hex(),"")
        assert node.rpc("eth_getCode",addr,"latest") == "0x"+runtime.hex()
        t = 10**18
        big = (CAP-1)//3
        for name,params in [
            ("balanced",(6000,10**24,10**24,10**24,10**24+9190*t)),
            ("skew",(6000,10**24,1000467*t,10**24,10**24+11994*t)),
            ("relative",(6000,10**23,10**24,t,11*10**22)),
            ("rejection",(6000,10**23,t,10**12,11*10**22)),
            ("small",(1,5*t,5*t,5*t,5*t+1)),
            ("large",(2**24-1,big,big,big,CAP-1)),
            ("lopsided",(6000,5*t,big,5*t,big)),
            ("reverse",(6000,big,5*t,big,CAP-1)),
        ]:
            d,v = calculate(*params)
            data = "0x"+bench.words(*params)
            result = node.call(addr,data)
            assert result == "0x"+bench.words(d,v),(name,result,d,v)
            gas = int(node.tx(addr,data)["gasUsed"],16)
            intrinsic = 21000+sum(4 if b==0 else 16 for b in bytes.fromhex(data[2:]))
            report["cases"].append(dict(name=name,params=params,d=d,v=v,
                gas=gas,execution=gas-intrinsic,idealErrorMicroUnits=ideal_error(params,d,v)))
            print(name,d,v,gas,gas-intrinsic)
        for data in ["0x","0x"+bench.words(2**24,1,1,1,1),"0x"+bench.words(1,CAP,1,1,1)]:
            assert node.call(addr,data) == {"revert":"0x"}
    (HERE/"search.json").write_text(json.dumps(report,indent=2)+"\n")

if __name__ == "__main__":
    main()
