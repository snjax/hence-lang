"""Compare solc's accept/reject decisions with pre-body traces of the exact runtimes."""
import json
import sys
from collections import Counter

from link import FILES, ROOT, HERE, external, signature, words, payable, write
from oracle import oracle

sys.path.insert(0,str(ROOT/"erc20"))
from chain import anvil


def cases(name, meta):
    # Expected body PC or None for rejection. Verify this annotation with solc.
    ids = {e["signature"]:e for e in meta["entries"]}
    for e in external(name):
        entry = ids[signature(e)]
        sel, pc = entry["selector"], entry["body"]
        args = list(words(e))
        def call(vals):
            return sel + ''.join(f'{v:064x}' for v in vals)
        vs = [1]*len(args)
        full = call(vs)
        yield "base",full,0,pc
        yield "trailing",full+"ff",0,pc
        yield "short",full[:-2],0,None
        yield "value",full,1,pc if payable(e) else None
        if args:
            yield "noArgs",sel,0,None
        for i,t in enumerate(args):
            vals = dict(address=[(2**160-1,True),(2**160,False)],
                        bool=[(0,True),(2,False)],
                        int128=[(2**127-1,True),(2**127,False),(2**256-2**127-1,False),
                                (2**256-2**127,True),(2**256-1,True)],
                        uint256=[(2**256-1,True)])
            for v,ok in vals[t]:
                data = call(vs[:i]+[v]+vs[i+1:])
                yield t+("Ok" if ok else "Bad"),data,0,pc if ok else None
    tab = meta["lookup"]
    known = {int(e["selector"],16) for e in ids.values()}
    for i in range(tab["modulus"]):
        s = i << tab["shift"]
        assert tab["multiplier"] == 1 and s not in known
        yield "unknownSlot",f'0x{s:08x}'+'00'*224,0,None
    for n in range(4):
        for v in (0,1):
            yield "tiny","0x"+"ff"*n,v,meta["receive"]+1 if not n and meta["receive"] else None


def compare(rpc,name):
    meta = json.loads((HERE/(name+".json")).read_text())
    bodies = {e["body"] for e in meta["entries"]}
    if meta["receive"] is not None:
        bodies.add(meta["receive"]+1)
    sender, target, reference = rpc.call("eth_accounts")[:3]
    rpc.call("anvil_setCode",target,(HERE/(name+".runtime.hex")).read_text().strip())
    rpc.call("anvil_setCode",reference,oracle(name))
    rows = Counter()
    for tag,data,v,expected in cases(name,meta):
        tx = {"from":sender,"to":reference,"data":data,"value":hex(v)}
        ok, result = rpc.query(tx)
        assert ok == (expected is not None), (name,tag,data,v,result)
        if ok and len(data)>=10:
            args = result[130:]
            assert result[2:66]==f'{32:064x}' and int(result[66:130],16)*2==len(args)
            assert data[10:].startswith(args) and len(data)-10-len(args) in (0,2)
        else:
            assert result == "0x"
        # Stop observing at the first body PC. No storage setup is needed
        # for the generated contract. Bound the cost of running the body.
        raw = bytes.fromhex(data[2:])
        budget = 22000+sum(40 if b else 10 for b in raw)
        trace = rpc.call("debug_traceCall",dict(tx,to=target,gas=hex(budget)),"latest",
                         {"disableStorage":True,"disableMemory":True,"disableStack":True})
        logs = trace["structLogs"]
        actual = next((row["pc"] for row in logs if row["pc"] in bodies),None)
        assert actual==expected,(name,tag,data,v,expected,actual,logs[-1])
        if not ok:
            assert trace["failed"] and logs[-1]["op"]=="REVERT" and trace["returnValue"] in ("","0x")
        rows[tag]+=1
        rows["accepted" if ok else "rejected"]+=1
    return dict(rows)


if __name__=="__main__":
    with anvil() as rpc:
        results = {}
        for name in FILES:
            results[name] = compare(rpc,name)
            print(name,results[name],flush=True)
        write(HERE/"differential.json",json.dumps(results,indent=2)+"\n")
