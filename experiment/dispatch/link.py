"""Relink the frozen experiment runtimes. Never edit the measurements used as inputs."""
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if not __debug__:
    raise RuntimeError("Assertions required")
FILES = dict(erc20="erc20/abi.json", uniswap="uniswap/upstream/uniswap_exchange.json", curve="curve/abi.json")


def read(p):
    return bytes.fromhex(p.read_text().strip().removeprefix("0x"))


def hexstr(data):
    return "0x" + data.hex()


def signature(e):
    return e["name"] + "(" + ",".join(p["type"] for p in e["inputs"]) + ")"


def external(name):
    entries = json.loads((ROOT / FILES[name]).read_text())
    return [e for e in entries if e["type"] == "function" and e["name"] != "__default__"]


def payable(e):
    return e.get("stateMutability") == "payable" or e.get("payable", False)


def words(e):
    for x in e["inputs"]:
        if x["type"] == "uint256[3]":
            yield from ["uint256"] * 3
        else:
            assert x["type"] in ("address", "uint256", "int128", "bool")
            yield x["type"]


def instructions(code):
    i = 0
    while i < len(code):
        n = 1 + (code[i] - 95 if 96 <= code[i] <= 127 else 0)
        yield i, code[i:i+n]
        i += n
    assert i == len(code)


def u16(n):
    return n.to_bytes(2, "big")


def decoders(code, name):
    # Recover the original case label independently of the new slot order.
    recv, body, skip, inline = None, {}, {}, {}
    pool = name == "curve"
    end = len(code) - (96 if name == "uniswap" else 0)
    ins = dict(instructions(code[:end]))
    if pool:
        # Preserve the compiler's five memory constants, discard the linear search.
        assert code[0xa1:0xa7] == bytes.fromhex("5f156101c057")
        skip[0] = 0xa7
        for p, op in ins.items():
            if op[0] == 0x63 and code[p+5:p+10] == bytes.fromhex("5f51141561"):
                assert code[p+12] == 0x57 and code[p-1] == 0x5b
                body[op[1:]] = p-1
                skip[p] = p+13
            if op[0] == 0x34:
                assert code[p:p+10] == bytes.fromhex("341561") + u16(p+9) + bytes.fromhex("575f80fd5b")
                skip[p] = p+10
    else:
        # solc emits PUSH4 selector EQ PUSH2 dest JUMPI. The V1 tree also has
        # LT branches. Remove the old tests and repeated defaults, keep STOP labels.
        for p, op in ins.items():
            if op[0] == 0x63 and code[p+5:p+7] == b'\x14\x61' and code[p+9] == 0x57:
                body[op[1:]] = int.from_bytes(code[p+7:p+9], "big")
        if name == "erc20":
            skip[0] = min(body.values())
            skip[0x21f] = 0x259
        else:
            # A leaf ends in a payable default call. One copy implements receive().
            start = 0
            for m in re.finditer(bytes.fromhex("6100653342610ac956"), code):
                if recv is None:
                    recv = m.start()
                skip[start] = m.start() if m.start() == recv else m.end()
                start = next((p for p, op in ins.items() if p >= m.end() and op == b'\x5b'
                              and (code[p+1:p+3] == b'\x80\x63' or
                                   (code[p+1] == 0x63 and code[p+6:p+8] == b'\x81\x10'))), None)
            assert len(skip) == 8 and start is None
        for p in body.values():
            assert ins[p] == b'\x5b'
            q = p+1
            # Drop calls to size-only or nonpayable-only helpers now in the guard.
            if code[q:q+4] == b'\x61'+u16(q+7)+b'\x61' and code[q+6:q+8] == b'\x56\x5b':
                t = int.from_bytes(code[q+4:q+6], "big")
                if t in ((0x21f,0x229,0x233) if name=="erc20" else (0x4c6,)):
                    skip[q] = q+8
        # In the token, replace calls to the two checked address loaders with
        # CALLDATALOAD. Each caller has already passed the corresponding guard.
        if name == "erc20":
            for p, op in ins.items():
                if op == b'\x61'+u16(p+7) and code[p+3:p+6] in (b'\x61\x02\x3d', b'\x61\x02\x4b'):
                    assert code[p+6:p+8] == b'\x56\x5b'
                    inline[p] = bytes([0x60, 4 if code[p+5] == 0x3d else 36, 0x35])
                    skip[p] = p+8
    assert len(set(body.values())) == len(body)
    return ins, body, recv, skip, inline, end


def search(keys):
    # Enumerate small arithmetic expressions. Fixed bounds, no gas trace used to
    # pick an ordering. Minimize average dispatch cost with a code-size penalty.
    keys = [int.from_bytes(k, 'big') for k in keys]
    best = {}
    n = len(keys)
    for cap in (1, 2, 3):
        stride = 4 + 11 * cap
        for m in range((n+cap-1)//cap, 2*n+1):
            for a in range(1,256,2):
                multiplied = [x*a for x in keys]
                for b in range(0 if a == 1 else 1, 32):
                    counts = [0]*m
                    extra = 0
                    for x in multiplied:
                        j = (x >> b) % m
                        if counts[j] == cap:
                            break
                        extra += counts[j]
                        counts[j] += 1
                    else:
                        cost = (8 if a != 1 else 0) + (6 if b else 0) + 22*extra/n
                        size = stride*m + 3*(int(a!=1)+int(b!=0))
                        score = cost + size/20
                        item = (score, size, cost, cap, m, a, b)
                        if cap not in best or item < best[cap]:
                            best[cap] = item
            if cap in best and (m+1)*stride/20 > best[cap][0]:
                break
    return sorted(best.values())


def guards(e, fail):
    jump = bytes([0x60, fail, 0x57])
    types = list(words(e))
    code = b'\x5b' + (b'' if payable(e) else b'\x34' + jump)
    code += bytes([0x60,4+32*len(types),0x36,0x10]) + jump
    for i, t in enumerate(types):
        if t == "uint256":
            continue
        code += bytes([0x60,4+32*i,0x35])
        code += bytes.fromhex(dict(address="60a01c",bool="60011c",int128="80600f0b1415")[t]) + jump
    return code


def creation(name, old, new, empty):
    folder = ROOT / name
    data = read(folder / ("init.hex" if name=="curve" else ("empty." if empty else "")+"creation.hex"))
    before, after = data.split(old)
    if name == "curve":
        assert len(before) == 488 and len(after) == 24
        patch = lambda b: b.replace(b'\x61'+u16(len(data)), b'\x61'+u16(512+len(new))).replace(
            b'\x61'+u16(488+len(old)), b'\x61'+u16(488+len(new)))
        return patch(before) + new + patch(after)
    assert not after and before.count(b'\x61'+u16(len(old))) == 1
    return before.replace(b'\x61'+u16(len(old)),b'\x61'+u16(len(new))) + new


def link(name, selectors, options, empty=False):
    old = read(ROOT / name / ("empty.runtime.hex" if empty else "runtime.hex"))
    ins, entries, recv, skip, inline, end = decoders(old, name)
    assert set(selectors) == set(entries)
    methods = {entries[k]: e for k,e in selectors.items()}
    _, _, _, cap, m, a, b = options[0]
    width = 4 + 11*cap
    start = old[0x13:0xa1] if name == "curve" else b""
    # Read selector. The body may keep the selector at the bottom of its stack.
    jump = b'\x36\x15\x61\x00\x00\x57' if recv is not None else b''
    calc = bytes.fromhex("5f3560e01c") + bytes([0x60,m,0x81])
    if a != 1:
        calc += bytes([0x60,a,0x02])
    if b:
        calc += bytes([0x60,b,0x1c])
    fail = len(start+jump+calc)+8
    base = fail+4
    head = start + jump + calc + bytes([0x06,0x60,width,0x02,0x60,base,0x01,0x56])
    assert len(head) == fail
    prefix = head + bytes.fromhex("5b5f80fd")
    init = base + m*width
    main = bytearray()
    offsets, lengths, fixups = {}, {}, []
    pc = 0
    while pc < end:
        offsets[pc] = init+len(main)
        if pc in skip:
            main.extend(inline.get(pc,b''))
            pc = skip[pc]
            continue
        if pc == recv:
            main.append(0x5b)
        op = ins[pc]
        if pc in methods:
            assert op == b'\x5b'
            block = guards(methods[pc], fail)
            lengths[pc] = len(block)
            main.extend(block)
        else:
            if op[0] == 0x61:
                dst = int.from_bytes(op[1:], 'big')
                if name == 'curve':
                    fix = old[pc+3] in (0x56,0x57)
                else:
                    # 997 happens to be both the V1 fee numerator and a JUMPDEST.
                    fix = (ins.get(dst) == b'\x5b' or dst >= end and dst < len(old))
                    if name=='uniswap' and pc >= 0x571 and dst==997:
                        fix = False
                if fix:
                    fixups.append((len(main)+1,dst))
            main.extend(op)
        pc += len(op)
    for at, dst in fixups:
        if dst >= end:
            addr = init+len(main)+dst-end
        else:
            assert ins[dst] == b'\x5b' and dst in offsets, (name,hex(dst))
            addr = offsets[dst]
            assert main[addr-init] == 0x5b
        main[at:at+2] = u16(addr)
    if recv is not None:
        prefix = prefix[:3]+u16(offsets[recv])+prefix[5:]
    table = [bytearray([0x5b]) for _ in range(m)]
    linkage = []
    for k,e in selectors.items():
        p = entries[k]
        addr = offsets[p]
        slot = ((int.from_bytes(k,"big") * a) >> b) % m
        table[slot].extend(b'\x80\x63'+k+b'\x14\x61'+u16(addr)+b'\x57')
        linkage.append(dict(signature=signature(e), selector=hexstr(k), slot=slot,
                            oldEntry=p, guard=addr, body=addr+lengths[p]))
    chunks = [(bytes(t)+bytes.fromhex("5f80fd")).ljust(width,b'\0') for t in table]
    assert all(len(t)==width for t in chunks)
    code = prefix + b''.join(chunks) + main + old[end:]
    assert len(code) <= 24576
    meta = dict(name=name, lookup=dict(base=base, stride=width, modulus=m, multiplier=a, shift=b),
                search=options, receive=offsets.get(recv), entries=linkage,
                sourceSHA256=hashlib.sha256(old).hexdigest(), runtimeSHA256=hashlib.sha256(code).hexdigest())
    return code, creation(name,old,code,empty), meta, offsets


def write(path, data):
    if "--write" in sys.argv:
        path.write_text(data)
    elif path.read_text()!=data:
        raise ValueError(f"Rebuild mismatch in {path}")


def build():
    for name in FILES:
        # Input manifest is computed separately with solc's methodIdentifiers.
        ids = json.loads((HERE/(name+".selectors.json")).read_text())
        items = external(name)
        keys = {bytes.fromhex(ids[signature(e)]): e for e in items}
        assert len(keys)==len(items)==len(ids), "Selector collision"
        options = search(keys)
        print(name, options, flush=True)
        for empty in ([False, True] if name=='erc20' else [False]):
            code, init, meta, offsets = link(name, keys, options, empty)
            tag = name + (".empty" if empty else "")
            write(HERE/(tag+".runtime.hex"), hexstr(code)+"\n")
            write(HERE/(tag+".creation.hex"), hexstr(init)+"\n")
            write(HERE/(tag+".json"), json.dumps(meta,indent=2)+"\n")
            print(tag, len(code), len(init), meta['lookup'], meta['receive'])
            yield tag, meta, offsets

if __name__=="__main__":
    list(build())
