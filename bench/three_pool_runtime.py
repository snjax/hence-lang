"""Run the original historical suite against three real five-CREATE deployments."""
import argparse
import functools
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / p) for p in ("backend", "scripts")]
import three_pool as poolgen
import curve_lp

HERE = ROOT / "experiment/curve"
OUT = ROOT / "bench/results/history/three-pool-runtime.json"


def run(mode, runtime=None):
    spec = importlib.util.spec_from_file_location("legacy", HERE / "bench.py")
    suite = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(suite)
    read, observe = suite.bytecode, suite.observe
    if runtime is None:
        runtime, _, _ = poolgen.runtime()
    init = poolgen.creation(runtime)
    token = curve_lp.runtime()[0]
    deploy_cost = []
    states = []

    with suite.anvil() as n:
        @functools.lru_cache(None)
        def keccak(data):
            return bytes.fromhex(n.rpc("web3_sha3","0x"+data.hex())[2:])
        suite.keccak256 = keccak
        if mode != "original":
            files = {"pool.init": "0x"+init.hex(), "pool.runtime": "0x"+runtime.hex()}
            suite.bytecode = lambda name: files[name] if name in files else read(name)
            suite.pool_slots = lambda n, addr: {suite.hexword(i): n.rpc(
                "eth_getStorageAt",addr,hex(i),"latest") for i in range(21)}

        def snapshot(node, pool, coins, lp):
            state = observe(node, pool, coins, lp)
            raw = {int(k,16):int(v,16) for k,v in suite.pool_slots(node,pool).items()}
            if mode == "original":
                slots = [int.from_bytes(keccak(i.to_bytes(32,"big")),"big")+j
                         for i in (0,1) for j in range(3)] + list(range(2,17))
                assert raw[0xffffff] == 0
            else:
                slots = list(range(21))
            states.append([raw[k] for k in slots])
            assert states[-1][3:6] == state["reserves"]
            return state

        suite.observe = snapshot
        profiles = [(s,s,d,10000000) for s,d in ((b"DAI",18),(b"USDC",6),(b"USDT",6))]
        profiles.append(curve_lp.PROFILE)

        def deploy(code, args):
            profile = profiles[len(deploy_cost)]
            assert args == suite.token_args(profile[0].decode(), profile[1].decode(), *profile[2:])
            data = "0x"+curve_lp.creation(token,*profile).hex() if mode == "linked" else code+args
            receipt = n.tx(None,data)
            deploy_cost.append(int(receipt["gasUsed"],16))
            addr = receipt["contractAddress"]
            if mode == "linked":
                assert n.rpc("eth_getCode",addr,"latest") == "0x"+token.hex()
            return addr

        n.deploy = deploy
        costs, sample, steps, probes, _ = suite.run(n,"baseline" if mode == "original" else "pool")
        assert len(deploy_cost) == 4 and len(steps) == 34 and len(states) == 35
        written = [x["state"].pop("roots")[1:] for x in steps.values()]
        gas = dict(runtime=len(bytes.fromhex(read("baseline.runtime")[2:])) if mode == "original" else len(runtime),
                   deployment=costs.pop("deploy"), tokens=deploy_cost, calls=costs, total=sum(costs.values()))
        return gas, states, written, steps, probes


def main():
    parser = argparse.ArgumentParser()
    flag = parser.add_mutually_exclusive_group()
    flag.add_argument("--check",action="store_true")
    flag.add_argument("--write",action="store_true")
    parser.add_argument("--view", type=Path,
                        help="LinkedUpdate package. Compare its runtime using a separate snapshot.")
    opts = parser.parse_args()
    runtime = None
    snapshot = OUT
    if opts.view:
        runtime = bytes.fromhex((opts.view/"runtime.hex").read_text())
        assert 0 < len(runtime) <= 24576
        snapshot = OUT.with_name("three-pool-linked-update.json")
    ref, states, roots, steps, probes = run("original")
    copies = 0
    for step in steps.values():
        calls = step["trace"]["calls"]
        for child in calls:
            if int(child["to"],16) == 4:
                assert (child["type"] == "CALL" and child["value"] == "0x0" and
                        child["input"] == child["output"] and not child["calls"] and "error" not in child)
                copies += 1
        calls[:] = [child for child in calls if int(child["to"],16) != 4]
    assert copies == 63
    output = {"original":ref}
    for mode in ("pool","linked"):
        gas, slots, tokens, got, extra = run(mode, runtime)
        assert slots == states, [(i, j, x,y) for i,(s,t) in enumerate(zip(slots,states))
                                 for j,(x,y) in enumerate(zip(s,t)) if x!=y][:4]
        if mode == "pool":
            assert tokens == roots
        for label in steps:
            for field in steps[label]:
                a,b = steps[label][field], got[label][field]
                assert a == b, (mode,label,field,a,b)
        assert extra == probes
        if runtime is not None:
            gas["runtimeSha256"] = hashlib.sha256(runtime).hexdigest()
        output[mode] = gas
        losses = {k:v-ref["calls"][k] for k,v in gas["calls"].items() if v >= ref["calls"][k]}
        print(mode,gas["runtime"],gas["deployment"],gas["total"],ref["total"],losses)
    report = json.dumps(output,indent=2)+"\n"
    if opts.write:
        snapshot.write_text(report)
    if opts.check:
        assert snapshot.read_text() == report


if __name__ == "__main__":
    main()
