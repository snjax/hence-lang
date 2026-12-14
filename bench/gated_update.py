"""Recheck the checked get_dy in a 38-way image against real Cancun execution."""
import argparse
from pathlib import Path

from stateful_pipeline import (LIMIT, chain, checked, check_gas_schedule, checked_update,
                               execute, lean_check, run_cases, toolchain, wire, word)
import linked_update
from backend import three_pool


RESULT = toolchain.ROOT / "bench/results/gated_update.tsv"
BASE = 100
FEE = 4_000_000


def probe(rpc,target,base):
    def data(sig,*args):
        return rpc.keccak(sig.encode())[:10] + b"".join(map(word,args)).hex()

    for sig, arguments, expected in [
            ("fee()",(),FEE), ("balances(uint256)",(0,),0), ("A()",(),BASE)]:
        tx = dict(base,to=target,data=data(sig,*arguments))
        assert rpc.query(tx) == (True,wire(word(expected)))
    query = data("get_dy(int128,int128,uint256)",0,1,10**18)
    # Exercise the busy guard at the same code address with a transient
    # store in the delegate frame's owner. The body must not run.
    code = bytes.fromhex("60015f5d365f5f375f5f365f73" + target[2:] + f"62{LIMIT:06x}f45000")
    wrapper = execute(rpc,dict(base,data=wire(checked.initcode(code))), (True,wire(code)))
    receipt = rpc.send(dict(base,to=wrapper["contractAddress"],data=query))
    assert receipt["status"] == "0x1" and not receipt["logs"]
    trace = rpc.call("debug_traceTransaction",receipt["transactionHash"],{"tracer":"callTracer"})
    child, = trace["calls"]
    assert child["type"] == "DELEGATECALL" and child["input"] == query
    assert child.get("error") == "execution reverted" and child.get("output","0x") == "0x"
    assert int(child["gasUsed"],16) == 120
    execute(rpc,dict(base,to=target,data=query,value="0x1"),(False,"0x"))


def replay(raw,package):
    field = checked.loads(package["plan.json"])
    methods, _ = three_pool.catalogue()
    rows = [(method[0],pc) for method,pc in zip(methods.values(),field["pcs"],strict=True)]
    tag,pc = rows[list(methods).index("get_dy")]
    rt = bytes.fromhex(package["runtime.hex"])
    args = (1234, 30, 40, 50, 60, BASE, FEE, 5_000_000_000)
    init = three_pool.creation(rt)+b"".join(map(word,args))
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        assert rpc.keccak(b"get_dy(int128,int128,uint256)")[:10] == hex(tag)
        deploy, vectors, modes = run_cases(rpc,"PoolView",field["plan"]["keys"],
            tag.to_bytes(4,"big"),init,rt,(0,0,0,FEE,BASE,BASE,0,0),probe=probe)
    # The method-specific theorem is invoked only for its own selector. For
    # empty/absent selectors the equation is FixedEntry.Checked.unknown.
    assert all(data[:4] == tag.to_bytes(4,"big") or
               int.from_bytes(data[:4].ljust(4,bytes(1)),"big") not in {t for t,_ in rows}
               for _,_,_,data,*_ in vectors)
    table = ",".join(f"⟨{t},{k}⟩" for t,k in rows)
    mode = f".divisor {field['mode']}" if type(field["mode"]) is int else "."+field["mode"]
    bill = f"""(do
      let r : IR.Bucket.Plan := {{ mode := {mode}, methods := [{table}], fallback := none }}
      if EVM.read 4 data == s.selector then
        IR.Checked.Update.Gated.bill s plan r ⟨{tag},{pc}⟩ {field['reply']} j f
      else
        let fee := IR.GatedBucket.fee r f + 5
        if budget < fee then some ⟨j,.exception,0,[]⟩
        else some ⟨j,.reverted [],budget-fee,[]⟩ : Option World.Execution.Outcome)"""
    lean_check("PoolView",raw,{"plan.json":checked.dumps(field["plan"])},vectors,
               prefix="import FormalEVM.IR.Checked.Update.Gated\n",bill=bill)
    rows = [["init_B","runtime_B","deploy","input_index","mode","frame_limit","frame_gas","output_or_exit"]]
    for (index,mode), (*_,limit,fee,out,_) in zip(modes,vectors,strict=True):
        rows.append([*deploy,index,mode,limit,fee,out])
    print("get_dy",*deploy,len(vectors),"metered calls plus busy, value and sibling probes")
    return "".join("\t".join(map(str,row)) + "\n" for row in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package",type=Path)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--write",action="store_true")
    action.add_argument("--check",action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    toolchain.activate()
    linked_update.build()
    src = toolchain.ROOT / "examples/checked/update/PoolView.fem"
    raw,layout = src.read_bytes(),checked.loads(src.with_suffix(".layout.json").read_text())
    pkg = {k:(args.package/k).read_bytes().decode() for k in linked_update.FILES}
    proposal = linked_update.propose(checked_update.describe(raw),layout)
    assert all(pkg[k] == v for k,v in proposal.items())
    assert pkg["Certificate.lean"] == linked_update.documents(raw,layout,pkg)[0]
    abi = checked.loads(pkg["abi.json"])
    assert sum(item["type"]=="function" for item in abi) == 38
    quote, = [item for item in abi if item.get("name")=="get_dy"]
    assert quote["stateMutability"] == "view"
    assert [item["type"] for item in quote["inputs"]] == ["int128","int128","uint256"]
    assert [item["type"] for item in quote["outputs"]] == ["uint256"]
    report = replay(raw,pkg)
    if args.write:
        RESULT.write_text(report)
    elif RESULT.read_text() != report:
        raise SystemExit(f"measurement differs from {RESULT}")


if __name__ == "__main__":
    main()
