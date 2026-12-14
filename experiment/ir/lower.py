"""Lift the optimized compiler inputs, schedule a checked ABI and resolve labels.
No linked runtime is read here. Only Lean emits final instructions.
"""
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "dispatch"))
import link

if not __debug__:
    raise RuntimeError("Assertions required")

# A symbolic label or an instruction. Layout is computed before resolving any
# address, including subroutine return labels, data addresses and receive.
def lower(name):
    pool = name == "curve"
    ids = json.loads((ROOT/"dispatch"/(name+".selectors.json")).read_text())
    methods = link.external(name)
    keys = {bytes.fromhex(ids[link.signature(e)]): e for e in methods}
    assert len(keys) == len(methods) == len(ids)
    old = link.read(ROOT/".work"/("ir-"+name+".runtime.hex"))
    ins, entries, recv, skip, inline, end = link.decoders(old,name)
    assert set(entries) == set(keys) and not inline
    targets = {entries[k]:e for k,e in keys.items()}
    _,_,_,cap,m,a,b = link.search(keys)[0]
    width = 4+11*cap
    layout = []
    labels = {}
    pc = 0

    def emit(data):
        nonlocal pc
        for _, op in link.instructions(data):
            layout.append((pc,op,None))
            pc += len(op)

    def label(key):
        assert key not in labels
        labels[key] = pc

    def ref(key, n=2):
        nonlocal pc
        layout.append((pc,bytes([95+n])+bytes(n),key))
        pc += n+1

    if pool:
        emit(old[0x13:0xa1])
    if recv is not None:
        emit(b'\x36\x15')
        ref(recv)
        emit(b'\x57')
    emit(bytes.fromhex('5f3560e01c') + bytes([96,m,129]))
    if a != 1:
        emit(bytes([96,a,2]))
    if b:
        emit(bytes([96,b,28]))
    emit(bytes([6,96,width,2]))
    ref("table",1)
    emit(b'\x01\x56')
    label("fail")
    emit(bytes.fromhex("5b5f80fd"))
    label("table")
    for i in range(m):
        base = pc
        emit(b'\x5b')
        for key in keys:
            if ((int.from_bytes(key,'big')*a) >> b) % m == i:
                emit(b'\x80\x63'+key+b'\x14')
                ref(entries[key])
                emit(b'\x57')
        emit(bytes.fromhex("5f80fd"))
        emit(bytes(base + width - pc))
    i = 0
    while i < end:
        if i in skip:
            i = skip[i]
            continue
        op = ins[i]
        if i == recv:
            label(i)
            emit(b'\x5b')
        if op == b'\x5b':
            label(i)
        if i in targets:
            assert op == b'\x5b'
            emit(link.guards(targets[i],labels["fail"]))
        elif op[0] == 97:
            dst = int.from_bytes(op[1:],"big")
            if pool:
                addr = old[i+3] in (86,87)
            else:
                addr = ins.get(dst) == b'\x5b' or end <= dst < len(old)
                if i >= 0x571 and dst == 997:
                    addr = False  # arithmetic constant also occurs as a label
            if addr:
                ref(dst)
            else:
                emit(op)
        else:
            emit(op)
        i += len(op)
    for i in range(end,len(old)):
        labels[i] = pc+i-end
    resolved = {off:(op if key is None else op[:1]+labels[key].to_bytes(len(op)-1,'big'))
                for off,op,key in layout}
    def dest(p):
        return resolved.get(p) == b'\x5b'
    data = old[end:]
    assert pc+len(data) <= 24576
    # The constructor only needs the size of the as-yet unassembled code.
    raw = link.read(ROOT/".work"/("ir-"+name+(".init.hex" if pool else ".creation.hex")))
    before, after = raw.split(old)
    size = pc+len(data)
    if pool:
        assert len(before)==488 and len(after)==24
        def adjust(q):
            for offset in [488,512]:
                q = q.replace(b'\x61'+link.u16(offset+len(old)),b'\x61'+link.u16(offset+size))
            return q
        before, after = adjust(before),adjust(after)
    else:
        assert not after and len(before)==12
        before = before.replace(b'\x61'+link.u16(len(old)),b'\x61'+link.u16(size))

    # Match whole instructions only. The checker re-expands each macro and
    # proves its denotation independently of the program suffix.
    patterns = {
        "add":("8101809111",""),
        "sub":("808210","9003"), "div":("8015","9004"),
        "mul":("808202821582848304141715","915050"),
        "b":("",""), "j":("","")
    }
    ops = list(resolved.items())
    def seq(h):
        return [q for _,q in link.instructions(bytes.fromhex(h))]
    macros = [(kind,seq(x),seq(y)) for kind,(x,y) in patterns.items()]
    rows, count, sites = [], Counter(), {}
    i = 0
    while i < len(ops):
        at,op = ops[i]
        if not rows or op == b'\x5b' or len(rows[-1])>24:
            rows.append([str(at)])
        for kind,pre,post in macros:
            n = len(pre)+len(post)+2
            chunk = [v for _,v in ops[i:i+n]]
            if len(chunk)!=n or chunk[:len(pre)]!=pre:
                continue
            imm = chunk[len(pre)]
            if imm[0]!=97 or chunk[len(pre)+1:] != [bytes([86 if kind=="j" else 87])]+post:
                continue
            dst = int.from_bytes(imm[1:],"big")
            assert dest(dst), (at,dst)
            if kind not in ("b","j"):
                assert [resolved[dst+k] for k in range(4)] == [b'\x5b',b'\x5f',b'\x5f',b'\xfd']
            sites.setdefault(kind,[]).append([at,dst])
            args = imm[1:]
            break
        else:
            kind,n,args = "i",1,op
        rows[-1].append(".".join([kind,*map(str,args)]))
        count[kind] += 1
        i += n
    for section in (data,before,after):
        rows.append(["bytes",*map(str,section)])
    (HERE/(name+".plan")).write_text("".join(" ".join(row)+"\n" for row in rows))
    (HERE/(name+".sites.json")).write_text(json.dumps(dict(count=count,sites=sites,
        entries={e["name"]:labels[k] for k,e in targets.items()}),separators=(",",":"))+"\n")
    print(name,dict(count))

if __name__ == "__main__":
    for tag in ("uniswap","curve"):
        lower(tag)
