"""Replay tracked writes and historical-pool price reads against real Cancun bytecode."""
import argparse
from itertools import permutations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from checked_expr import (MAX, chain, check_gas_schedule, checked, execute, fit,
                          intrinsic, isolated, toolchain, word)
from checked_pipeline import UNIT, quote, solve
import checked_update

RESULT = toolchain.ROOT / "bench/results/checked_update.tsv"
LIMIT = 1_000_000
TIME = 2_100_000_000


def inputs(name):
    if name in ("Pair", "Clock"):
        for n in [7, 11, MAX, 0, 3]:
            yield None, (n,)
        return
    coins = (10**20, 447321289, 31000000)
    for initial, future, start, end in [
            (100, 900, -300, 800), (800, 500, -100, 301), (900, 500, -200, 0)]:
        for i, j in permutations(range(3), 2):
            yield (*coins, 4_000_000, initial, future, start, end), (i, j, UNIT[i])
    for ramp in [(100,900,5,100), (MAX,1,-30,50), (0,0,0,0), (0,500,100,0)]:
        yield (*coins, 0, *ramp), (0, 1, UNIT[0])
    for args in [(1,1,1), (0,3,1), (2**127,1,1), (1,2**128,1),
                 (MAX,1,1), (1,MAX,1), (2**256-2**127,0,1), (2,1,MAX), (0,1,0)]:
        yield (*coins, 0, 500, 500, 0, 0), args


def reference(name, before, now, args, static):
    try:
        if name == "PoolView":
            x,y,z,fee,a,b,t0,t1 = before
            amp = b
            if now < t1:
                delta = fit(abs(b-a)*fit(now-t0))//fit(t1-t0)
                amp = fit(a+delta if b > a else a-delta)
            return quote(x,y,z,amp,fee,*args,[]), before
        if name == "Pair":
            x,y = before
            after = (fit(y+args[0]), x)
            out = fit(after[0]+fit(x+y))
        else:
            last,total = before
            elapsed, principal = fit(now-last), args[0]
            mean = solve(fit(elapsed+principal), 128, lambda v: fit(v + fit(elapsed*principal)//v)//2, [])
            out = fit(total+mean)
            after = now, out
        return ("exception", before) if static else (out, after)
    except ArithmeticError:
        return "revert", before


def lean_check(name, raw, package, vectors, *, prefix="", bill="IR.Checked.Update.bill s plan j f"):
    """Evaluate the very same bill used by the replayed theorem, including faults."""
    rows = ",\n".join(f"({list(pre)},{time},{str(ro).lower()},{list(data)},{gas})"
                     for pre,time,ro,data,gas,_,_,_ in vectors)
    cross = ""
    if name == "PoolView":
        cross = """
    if data.length ≥ 100 && (EVM.read 4 data == s.selector) then
      let [x,y,z,fee,a,b,t0,t1] := vals | throw (IO.userError "state")
      let args := [4,36,68].map (fun offset => EVM.read 32 (data.drop offset))
      let [i,k,dx] := args | throw (IO.userError "arguments")
      let price := (DSL.ThreePool.Math.ramp a b t0 t1 time).bind
        (fun amp => DSL.ThreePool.Math.getDy ⟨x,y,z⟩ amp fee i k dx)
      let expected := (DSL.Fixed.Atom.int128.accepts i && DSL.Fixed.Atom.int128.accepts k &&
        (DSL.Fixed.index (DSL.Fixed.signed i) (2^127)).isSome &&
        (DSL.Fixed.index (DSL.Fixed.signed k) (2^127)).isSome)
      unless expected == s.accepts args do throw (IO.userError "signed decoding")
      let actual := if s.accepts args then s.eval vals time args else none
      unless actual == price.map (fun n => [n]) do
        throw (IO.userError ("historical pricing disagrees " ++ toString args))
"""
    script = f"""{prefix}import FormalEVM.IR.Checked.Update.Contract
import FormalEVM.DSL.ThreePool.Math
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open FormalEVM
def cases : List (List Nat × Nat × Bool × EVM.Bytes × Nat) := [{rows}]
#eval show IO Unit from do
  let .ok s := DSL.Source.CheckedUpdate.parse {list(raw)} | throw (IO.userError "source")
  let plan : IR.Checked.Update.Plan := {checked.update_hint(package["plan.json"])}
  for (vals,time,ro,data,budget) in cases do
    let read := fun (_ : World.Address) (k : Nat) => ((plan.keys.zip vals).lookup k).getD 0
    let t : Fin EVM.modulus := ⟨time % EVM.modulus, Nat.mod_lt _ (by decide)⟩
    let j : World.Execution.State := {{ledger := {{state := {{timestamp := t, current := read, original := read}}}}}}
    let addr : World.Address := ⟨100,by decide⟩
    let f : World.Frame := ⟨addr,addr,addr,0,data,budget,ro⟩
    let some a := {bill} | throw (IO.userError "unsupported")
    let result := match a.exit with
      | .returned data => toString (EVM.read 32 data)
      | .reverted _ => "revert"
      | _ => "exception"
    IO.println (toString (f.gas-a.gasLeft) ++ " " ++ result ++ " " ++
      toString (plan.keys.map (a.pending.ledger.state.current addr)))
{cross}"""
    with TemporaryDirectory(dir=checked.WORK) as folder:
        path = Path(folder) / "Compare.lean"
        path.write_text(script)
        proc = subprocess.run(["lean", path], cwd=checked.ROOT, env=checked.verify.environment(folder),
                              text=True, stdout=subprocess.PIPE)
        if proc.returncode:
            raise ValueError(proc.stdout[:2000])
        got = proc.stdout.splitlines()
    expected = [f"{fee} {out} {list(post)}" for *_,fee,out,post in vectors]
    assert len(got) == len(expected), (len(got),got[:3])
    for i,(a,b) in enumerate(zip(expected,got)):
        assert a == b, (name,i,a,b)


def wire(data):
    return "0x" + data.hex()


def wrapper(target, static):
    # Forward the exact data, request LIMIT child gas, observe it via callTracer.
    return bytes.fromhex("365f5f375f5f365f" + ("" if static else "5f") + "73" + target[2:]
                         + f"62{LIMIT:06x}" + ("fa" if static else "f1") + "5000")


def run(rpc, name, package):
    check_gas_schedule(rpc)
    keys = checked.loads(package["plan.json"])["keys"]
    meter = checked.loads(package["meter.json"])
    tag = meter["selector"].to_bytes(4, "big")
    fn = {"Pair":"push", "Clock":"accrue", "PoolView":"get_dy"}[name]
    uint = {"name":"", "type":"uint256"}
    index = {"name":"", "type":"int128"}
    inputs_abi = [index,index,uint] if name == "PoolView" else [uint]
    mutability = "view" if name == "PoolView" else "nonpayable"
    assert checked.loads(package["abi.json"]) == [dict(type="function",name=fn,inputs=inputs_abi,
                                                       outputs=[uint],stateMutability=mutability)]
    signature = fn + "(" + ",".join(x["type"] for x in inputs_abi) + ")"
    assert rpc.keccak(signature.encode())[:10] == wire(tag)
    init, rt = [bytes.fromhex(package[k+".hex"]) for k in ("creation","runtime")]
    return run_cases(rpc, name, keys, tag, init, rt, tuple(0 for _ in keys), meter["deployment"])


def run_cases(rpc, name, keys, tag, init, rt, before, expected_deploy=None, probe=None):
    base = {"from":rpc.call("eth_accounts")[0], "gas":hex(5_000_000)}

    def deploy(init, rt):
        receipt = execute(rpc, dict(base,data=wire(init)), (True,wire(rt)))
        return receipt["contractAddress"], int(receipt["gasUsed"],16)

    target, spent = deploy(init,rt)
    if expected_deploy is not None:
        assert spent == expected_deploy
    assert rpc.call("eth_getCode", target, "latest") == wire(rt)
    if probe:
        probe(rpc, target, base)
    wrappers = [wrapper(target,static) for static in (False,True)]
    callers = [deploy(checked.initcode(w),w)[0] for w in wrappers]

    def storage():
        return tuple(int(rpc.call("eth_getStorageAt", target, wire(word(k)), "latest"),16) for k in keys)

    assert storage() == before
    vectors = []
    details = []
    now = TIME
    for index,(seed,args) in enumerate(inputs(name)):
        raw = tag + b"".join(map(word,args))
        runs = [(True,"static",raw), (False,"call",raw)]
        if index == 0:
            runs.extend([(False,"trailing",raw+b"\x00\x01"), (False,"short",raw[:-1]),
                         (False,"empty",b""), (False,"unknown",bytes([tag[0]^1])+raw[1:])])
        for static,mode,data in runs:
            now += 60
            if seed:
                before = (*seed[:-2], now+seed[-2], now+seed[-1])
                for k,v in zip(keys,before,strict=True):
                    rpc.call("anvil_setStorageAt", target, wire(word(k)), wire(word(v)))
            assert storage() == before
            result,post = (reference(name,before,now,args,static) if data.startswith(raw)
                           else ("revert",before))
            if index == 0 and mode == "call":
                # Measure with spare gas, then replay from the same prestate at
                # the predicted boundary. Pair's second warm SSTORE writes zero
                # to zero and still needs gasleft > 2300 before the 25-gas exit.
                with isolated(rpc):
                    rpc.call("evm_setNextBlockTimestamp",now)
                    tx = dict(base,to=target,data=wire(data))
                    # eth_call at "latest" still sees the previous timestamp.
                    first = rpc.send(tx)
                    assert first["status"] == "0x1" and not first["logs"]
                    first_trace = rpc.call("debug_traceTransaction",first["transactionHash"],
                                           {"tracer":"callTracer"})
                    assert first_trace["output"] == wire(word(result))
                    paid = int(first["gasUsed"],16) - intrinsic(data)
                need = paid + (2301-100-25 if name == "Pair" else 0)
                for gas,ok in [(need-1,False), (need,True)]:
                    with isolated(rpc):
                        rpc.call("evm_setNextBlockTimestamp",now)
                        trial = rpc.send(dict(tx,gas=hex(gas+intrinsic(data))))
                        trace = rpc.call("debug_traceTransaction",trial["transactionHash"],
                                         {"tracer":"callTracer"})
                        assert trial["status"] == hex(int(ok)) and not trial["logs"], trial
                        assert trace.get("output","0x") == (wire(word(result)) if ok else "0x")
                        used = int(trial["gasUsed"],16) - intrinsic(data)
                        assert used == (paid if ok else gas)
                        assert storage() == (post if ok else before)
                        vectors.append((before,now,False,data,gas,used,
                                        result if ok else "exception", storage()))
                        details.append((index,"exact" if ok else "short_gas"))
            rpc.call("evm_setNextBlockTimestamp",now)
            receipt = rpc.send(dict(base,to=callers[static],data=wire(data)))
            assert receipt["status"] == "0x1" and not receipt["logs"]
            trace = rpc.call("debug_traceTransaction", receipt["transactionHash"], {"tracer":"callTracer"})
            child, = trace["calls"]
            assert child["type"] == ("STATICCALL" if static else "CALL") and not child.get("calls")
            assert child["input"] == wire(data) and int(child["gas"],16) == LIMIT
            fee = int(child["gasUsed"],16)
            status = {None:"return","execution reverted":"revert",
                      "StateChangeDuringStaticCall":"exception"}[child.get("error")]
            output = child.get("output","0x")
            assert status == ("return" if isinstance(result,int) else result), (name,index,mode,status,result)
            assert output == (wire(word(result)) if isinstance(result,int) else "0x")
            assert storage() == post
            vectors.append((before,now,static,data,LIMIT,fee,result,post))
            details.append((index,mode))
            before = post
    return (len(init),len(rt),spent), vectors, details


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--write", action="store_true")
    parser.add_argument("--packages", type=Path, help="compare existing deliveries without repeating kernel replay")
    parser.add_argument("--only", choices=("Pair","Clock","PoolView"), help="diagnostic run without result table")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    checked_update.build()
    subprocess.run(["lake","build","FormalEVM.DSL.ThreePool.Math"],cwd=checked.ROOT,check=True)
    rows = [["contract","init_B","runtime_B","deploy","input_index","mode","frame_limit","frame_gas","output_or_exit","post"]]
    for name in ("Pair","Clock","PoolView"):
        if args.only and args.only != name:
            continue
        source = checked.ROOT / "examples/checked/update" / (name + ".fem")
        raw = source.read_bytes()
        path = source.with_suffix(".layout.json")
        layout = checked.loads(path.read_text()) if path.exists() else None
        proposed = checked_update.propose(checked_update.describe(raw),layout)
        if args.packages:
            pkg = {k:(args.packages/name/k).read_bytes().decode() for k in checked.FILES}
            assert all(pkg[k] == v for k,v in proposed.items())
            assert pkg["Certificate.lean"] == checked.documents(raw,pkg,update=True)[0]
        else:
            pkg = checked_update.check(raw, proposed, layout)
        with chain.anvil() as rpc:
            deploy, vectors, details = run(rpc,name,pkg)
        lean_check(name,raw,pkg,vectors)
        for (index,mode), (*_,limit,fee,out,post) in zip(details,vectors,strict=True):
            rows.append([name,*deploy,index,mode,limit,fee,out,",".join(map(str,post))])
        print(name,*deploy,len(vectors),"calls",flush=True)
    if args.only:
        return
    report = "".join("\t".join(map(str,row)) + "\n" for row in rows)
    if args.write:
        RESULT.write_text(report)
    elif RESULT.read_text() != report:
        raise SystemExit(f"measurement differs from {RESULT}")


if __name__ == "__main__":
    main()
