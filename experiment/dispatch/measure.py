"""Rerun each original workload against the original, frozen and linked runtimes."""
import hashlib
import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ROLES = ["original","previous","checked"]


def info(code):
    assert code.startswith("0x")
    raw = bytes.fromhex(code[2:])
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}


def images(name):
    source = {"erc20":("reference.creation.hex","reference.runtime.hex"),
              "uniswap":("upstream/exchange.txt","original.hex"),
              "curve":("baseline.init.hex","baseline.runtime.hex")}[name]
    paths = [[ROOT/name/x for x in source],
             [ROOT/name/("init.hex" if name=="curve" else "creation.hex"),ROOT/name/"runtime.hex"],
             [HERE/(name+".creation.hex"),HERE/(name+".runtime.hex")]]
    return [dict(creation=a.read_text().strip(), runtime=b.read_text().strip()) for a,b in paths]


def report(codes, deploy, gas, success, extra):
    assert all(set(g)==set(gas[0]) for g in gas) and set(success)<=set(gas[0])
    assert len(success)==len(set(success))
    return dict(variants={role:dict(creation=info(c["creation"]),runtime=info(c["runtime"]),deploy=d,
                                    successfulGas=sum(g[k] for k in success),totalGas=sum(g.values()))
                          for role,c,d,g in zip(ROLES,codes,deploy,gas)},
                successes=len(success), receipts=len(gas[0]),
                calls={k:dict(success=k in success,**{role:g[k] for role,g in zip(ROLES,gas)})
                       for k in gas[0]}, extra=extra)


def erc20(codes):
    import chain, build, run
    cfg = build.configuration()
    ref = build.compile_token("Reference",cfg,1000000,True)
    assert all(ref[k]==v for k,v in codes[0].items())
    plain = {k:(HERE/("erc20.empty."+k+".hex")).read_text().strip() for k in codes[0]}
    with chain.anvil() as rpc:
        def sample(validation):
            result = [chain.measure(rpc,dict(ref,**c),dict(cfg,typedBalance=(i!=3)),
                                    validation_only=validation) for i,c in enumerate(codes+[plain])]
            assert result[0]["steps"]==result[1]["steps"] and result[0]["states"]==result[1]["states"]
            run.compare(dict(reference=result[0],typed=result[2],empty=result[3]))
            return result
        a = sample(False)
        b = sample(True)
    extra = dict(validationSteps=len(b[0]["steps"]),ordinary=[run.totals(x)["ordinary"] for x in a[:3]],
                 emptyBalanceError=run.totals(a[3]))
    return report(codes,[x["deployment"]["gas"] for x in a[:3]],[x["gas"] for x in a[:3]],
                  [s["label"] for s in a[0]["steps"] if s["success"]],extra)


def uniswap(codes):
    import bench, matrix
    with bench.local_node() as rpc:
        f,s = bench.compile_code("Fixture.sol","Solidity",200), bench.signatures(rpc)
        a = [bench.trial(rpc,f,s,c["creation"],0) for c in codes]
        for c,x in zip(codes,a):
            assert c["runtime"]==x.runtime
            bench.verify(a[0],x)
        profiles = []
        for seed,scale in matrix.PROFILES:
            pair = []
            for c in (codes[0],codes[2]):
                snap = rpc("evm_snapshot")
                x = matrix.scenario(rpc,f,s,c["creation"],seed,scale)
                assert x.runtime == c["runtime"]
                pair.append(x)
                assert rpc("evm_revert",snap)
            bench.verify(*pair)
            profiles.append(dict(seed=seed,calls=bench.gas_rows(*pair)))
    rows = [row for p in profiles for row in p["calls"].values()]
    extra = dict(profiles=profiles,receipts=len(rows),cheaper=sum(r["saved"]>0 for r in rows),
                 totals=[sum(r[k] for r in rows) for k in ("original","candidate")])
    return report(codes,[x.deploy_gas for x in a],[x.gas for x in a],list(a[0].gas),extra)


def curve(codes):
    import bench
    original_read = bench.bytecode
    trials = []
    for c in codes:
        def bytecode(k):
            if k in ("init","runtime"):
                return c["creation" if k=="init" else k]
            return original_read(k)
        bench.bytecode = bytecode
        with bench.anvil() as node:
            x = bench.run(node,"candidate")
        if trials:
            assert trials[0][1:]==x[1:]
        trials.append(x)
    gas = [x[0] for x in trials]
    return report(codes,[g.pop("deploy") for g in gas],gas,
                  [k for k,v in trials[0][2].items() if v["success"]],
                  dict(observations=len(trials[0][3])))


if __name__=="__main__":
    name = sys.argv[1]
    run = dict(erc20=erc20,uniswap=uniswap,curve=curve)[name]
    sys.path.insert(0,str(ROOT/name))
    result = run(images(name))
    assert result["variants"]["checked"]["runtime"]["sha256"] == json.loads(
        (HERE/(name+".json")).read_text())["runtimeSHA256"]
    out = HERE/(name+".gas.json")
    data = json.dumps(result,indent=2)+"\n"
    if "--write" in sys.argv:
        out.write_text(data)
    else:
        assert out.read_text() == data, out
    print(name,result["successes"],[(v['runtime']['bytes'],v['deploy'],v['successfulGas'])
          for v in result["variants"].values()],flush=True)
