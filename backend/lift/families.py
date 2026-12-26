"""Storage tables of compiled code: what the layout of the compiler says, and what the code itself does.

A table is a path from a literal slot. {"map": "key-slot"} is keccak(key . here), as in Solidity, {"map": "slot-key"} is
keccak(here . key), as in Vyper, {"list": n} is keccak(here) + n*i, {"hash": 1} is keccak(here), {"row": n, "size": m} is
here + n*i for i < m, and {"field": k} is here + k. The fields stand behind each other from the end of the path on.
"""
import itertools

from ..core.evm import disassemble, hash_words
from . import term
from .walk import nodes


def path(slot, order="key-slot"):
    """The root, the steps, the keys and the distance of a slot that no known table has, or None. ORDER decides where a hash of
    two words has its table if both could be it."""
    c, parts = term.linear(slot)
    if not parts:
        return slot, (), (), 0
    hashed = [t for t, k in parts.items() if t[0] == "hash" and k == 1]
    if len(hashed) > 1:
        return None
    rest = {t: k for t, k in parts.items() if t not in hashed}
    stride = abs(term.signed(next(iter(rest.values())))) if len(rest) == 1 else 1
    if not hashed:          # an array of fixed length. A slot that a loop counts up is none
        return None if stride == 1 and not c and all(t[0] == "phi" for t in rest) else (c, (("row", stride, None),), (index(rest, stride),), 0)
    h = hashed[0]
    if len(h) == 2:         # the elements of a list
        inner = path(h[1], order)
        if inner is None:
            return None
        root, steps, keys, off = inner
        # A constant index cannot be told from a field, so it counts as one.
        return root, steps + field(off) + (("list", stride),), keys + (index(rest, stride),), term.signed(c)
    if len(h) != 3:
        return None
    ways = [("key-slot", h[2], h[1]), ("slot-key", h[1], h[2])]

    def table(x):
        return isinstance(x, int) or term.split(x)[0] != 0 and term.split(x)[0][0] == "hash"
    ways = [w for w in ways if table(w[1])] or ways
    way = next((w for w in ways if w[0] == order), ways[0])
    inner = path(way[1], order)
    if inner is None:
        return None
    root, steps, keys, off = inner
    steps, keys = steps + field(off) + (("map", way[0]),), keys + (way[2],)
    if rest:
        return root, steps + field(term.signed(c)) + (("row", stride, None),), keys + (index(rest, stride),), 0
    return root, steps, keys, term.signed(c)


def field(n):
    return (("field", n),) if n else ()


def index(parts, stride, c=0):
    return term.total(c // stride, {t: term.signed(k) // stride for t, k in parts.items()})


def keys(slot, t):
    """The keys with which SLOT is in the table T, or None."""
    return back(term.add(slot, t["offset"], -1), t["root"], t["steps"])


def back(x, root, steps):
    last = max((i for i, s in enumerate(steps) if s[0] in ("map", "list", "hash")), default=None)
    rows = [s for s in steps[0 if last is None else last+1:] if s[0] == "row"]
    x = term.add(x, sum(s[1] for s in steps[0 if last is None else last+1:] if s[0] == "field"), -1)
    if last is None:
        return spread(term.add(x, root, -1), rows)
    kind, how = steps[last][:2]
    if kind == "list":
        rows = [("row", how, None), *rows]
    for h, k in term.linear(x)[1].items():
        if k != 1 or h[0] != "hash" or len(h) != (3 if kind == "map" else 2):
            continue
        if kind == "map":
            key, inner = h[1:] if how == "key-slot" else h[:0:-1]
        else:
            key, inner = None, h[1]
        first = back(inner, root, steps[:last])
        then = None if first is None else spread(term.add(x, h, -1), rows)
        if then is not None:
            return first + ((key,) if kind == "map" else ()) + then
    return None


def spread(x, rows):
    """The indices i, j, ... with X = i * stride + j * stride' + ..., the longest stride first."""
    c, parts = term.linear(x)
    c, given = term.signed(c), [{} for _ in rows]
    for t, k in parts.items():
        if t[0] == "hash":      # the slot of another table, and no index
            return None
        i = next((i for i, r in enumerate(rows) if term.signed(k) % r[1] == 0), None)
        if i is None:
            return None
        given[i][t] = k
    out = []
    for i, r in enumerate(rows):
        n = c // r[1] if c >= 0 or i == len(rows)-1 else 0
        c -= n*r[1]
        j = index(given[i], r[1], n*r[1])
        first, moves = term.linear(j)
        if r[2] is not None and not (-1 if moves else 0) <= term.signed(first) < r[2]:      # a loop can begin with the length in front
            return None
        out.append(j)
    return tuple(out) if c == 0 else None


def order(slots):
    """Which of the two ways to hash a key the code uses."""
    votes = {"key-slot": 0, "slot-key": 0}
    for s in slots:
        base = term.split(s)[0] if isinstance(s, tuple) else 0
        if isinstance(base, tuple) and base[0] == "hash" and len(base) == 3:
            if isinstance(base[2], int) and not isinstance(base[1], int):
                votes["key-slot"] += 1
            if isinstance(base[1], int) and not isinstance(base[2], int):
                votes["slot-key"] += 1
    return max(votes, key=votes.get)


def still(tree, trees):
    """The storage words that never change: the constructor leaves the same number there on every way, and no method writes them. TREE is
    that of the constructor. A slot whose number is not known could be any of those that are written by their number."""
    if tree is None:
        return {}
    known, wrote = {}, {}

    def unknown(slot):
        """Whether this could be the slot of any number. A place behind the hash of a key is none."""
        return term.literal(slot) is None and not any(x[0] == "hash" and k == 1 for x, k in term.linear(slot)[1].items())

    def left(b):
        """What a creation that comes from here leaves behind: slot -> number, with None for one that is not known. None if none comes from here."""
        if id(b) in known:
            return known[id(b)]
        ways = [x for x in map(left, [x for x in b.end if hasattr(x, "end")]) if x is not None]
        if not ways and b.end[0] not in ("return", "stop"):
            known[id(b)] = None
            return None
        out = {s: ways[0].get(s) if all(w.get(s) == ways[0].get(s) for w in ways) else None for s in set().union(*ways)} if ways else {}
        for x in reversed(b.steps):
            if x[0] == "store" and (at := term.literal(x[2])) is not None:
                out.setdefault(at, x[3] if isinstance(x[3], int) else None)
        known[id(b)] = out
        return out
    for x in (x for b in nodes(tree) for x in b.steps if x[0] == "store"):
        if unknown(x[2]):
            return {}
        wrote.setdefault(term.literal(x[2]), set()).add(x[3])
    numbers = {s: v for s, v in (left(tree) or {}).items() if v is not None and wrote[s] == {v}}
    for t in trees.values():
        for kind, _, slot, _ in accesses(t):
            if kind == "store":
                if unknown(slot):
                    return {}
                numbers.pop(term.literal(slot), None)
    return numbers


def aliases(build):
    """What the types stand for that a source defines with `type Name is uint8`, as far as the ABI or a source says it."""
    out, todo = {}, [e for e in build.get("abi", []) if isinstance(e, dict)]
    while todo:
        e = todo.pop()
        todo += [x for k in ("inputs", "outputs", "components") for x in e.get(k) or ()]
        if (name := e.get("internalType")) and e.get("type") != "tuple" and " " not in name:
            out.setdefault(name, e["type"])
    return {**{e["name"]: e["is"] for e in build.get("declared", []) if e["type"] == "type"}, **out}


def solidity(layout, named=None):
    """The tables of a storage layout of solc. NAMED has the types that a source defines."""
    types, out = {k: dict(t) for k, t in (layout["types"] or {}).items()}, []       # a contract without storage has null here
    for k, t in types.items():
        if k.startswith("t_userDefinedValueType"):
            t["label"] = (named or {}).get(t["label"], "bytes32" if t["numberOfBytes"] == "32" else f"uint{8*int(t['numberOfBytes'])}")

    def walk(name, slot, offset, kind, root, steps, keys):
        t = types[kind]
        n = int(t["numberOfBytes"])
        base = (root, steps + field(slot)) if steps else (root+slot, steps)
        if t["encoding"] == "mapping":
            walk(name, 0, 0, t["value"], base[0], base[1] + (("map", "key-slot"),), keys + (types[t["key"]]["label"],))
        elif t["encoding"] == "dynamic_array":
            out.append(dict(name=f"{name}_length", type="uint256", offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
            size = int(types[t["base"]]["numberOfBytes"])
            if size > 16:       # elements that share a slot have no table yet
                walk(name, 0, 0, t["base"], base[0], base[1] + (("list", -(-size//32)),), keys + ("uint256",))
        elif t["encoding"] == "bytes":      # up to 31 bytes stand beside the length, more of them behind the hash
            out.append(dict(name=name, type=t["label"], offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
            out.append(dict(name=f"{name}_words", type="bytes32", offset=0, shift=0, bits=256, root=base[0], steps=base[1] + (("list", 1),), keys=keys + ("uint256",), of=name))
        elif "members" in t:
            for m in t["members"]:
                walk(f"{name}.{m['label']}", slot+int(m["slot"]), m["offset"], m["type"], root, steps, keys)
        elif "base" in t:       # an array of fixed length
            size, count = int(types[t["base"]]["numberOfBytes"]), int(t["label"].rpartition("[")[2].rstrip("]"))
            if size > 16:
                walk(name, 0, 0, t["base"], base[0], base[1] + (("row", -(-size//32), count),), keys + ("uint256",))
            else:
                for i in range(min(count, 256)):
                    walk(f"{name}.{i}", slot + i//(32//size), i % (32//size)*size, t["base"], root, steps, keys)
        else:
            out.append(dict(name=name, type=t["label"], offset=slot, shift=8*offset, bits=8*n, root=root, steps=steps, keys=keys))
    for s in layout["storage"]:
        walk(s["label"], int(s["slot"]), s["offset"], s["type"], 0, (), ())
    return out


def comma(text):
    """The parts of `a, b[c, d]`."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "[(") - (c in "])")
        if c == "," and not depth:
            out.append(text[start:i].strip())
            start = i+1
    return [*out, text[start:].strip()]


def slots(kind):
    """How many slots a type of Vyper takes, or None for a struct."""
    if kind.startswith("HashMap["):
        return 1
    if kind.startswith(("String[", "Bytes[")):
        return 1 - (-int(kind.partition("[")[2][:-1])//32)
    if kind.startswith("DynArray["):
        base, count = comma(kind[len("DynArray["):-1])
        return None if slots(base) is None else 1 + slots(base)*int(count)
    if kind.endswith("]"):
        base, _, count = kind[:-1].rpartition("[")
        return None if slots(base) is None else slots(base)*int(count)
    return 1 if kind[0].islower() else None


def vyper(layout):
    """The tables of a storage layout of Vyper. It names a struct without its fields, and each field has a slot of its own."""
    out = []

    def walk(name, slot, kind, root, steps, keys, n):
        kind = kind.removesuffix(" declaration object")
        base = (root, steps + field(slot)) if steps else (root+slot, steps)
        if kind.startswith("HashMap["):
            key, value = comma(kind[len("HashMap["):-1])
            walk(name, 0, value, base[0], base[1] + (("map", "slot-key"),), keys + (key,), None)
        elif kind.startswith("DynArray[") and slots(kind):
            of, count = comma(kind[len("DynArray["):-1])
            out.append(dict(name=f"{name}_length", type="uint256", offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
            root, steps = (root, steps + field(slot+1)) if steps else (root+slot+1, steps)
            walk(name, 0, of, root, steps + (("row", slots(of), int(count)),), keys + ("uint256",), None)
        elif kind.endswith("]") and not kind.startswith(("String[", "Bytes[", "DynArray[")) and slots(kind):
            of, _, count = kind[:-1].rpartition("[")
            walk(name, 0, of, base[0], base[1] + (("row", slots(of), int(count)),), keys + ("uint256",), None)
        elif kind.startswith(("String[", "Bytes[")):        # the length and then the bytes
            out.append(dict(name=name, type=kind, offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
            root, steps = (root, steps + field(slot+1)) if steps else (root+slot+1, steps)
            out.append(dict(name=f"{name}_words", type="bytes32", offset=0, shift=0, bits=256, root=root, steps=steps + (("row", 1, slots(kind)-1),), keys=keys + ("uint256",), of=name))
        else:       # a name with a capital letter is a struct if it takes several slots, and a contract otherwise
            out.append(dict(name=name, type="address" if n == 1 and kind.isidentifier() and kind[0].isupper() else kind, offset=slot, shift=0, bits=256,
                            root=root, steps=steps, keys=keys, slots=n))
    for name, x in layout.get("storage_layout", {}).items():
        if isinstance(x, dict) and "slot" in x:
            walk(name, x["slot"], x["type"], 0, (), (), x.get("n_slots"))
    return out


def declared(build):
    layout = build.get("storageLayout") or {}
    return solidity(layout, aliases(build)) if "storage" in layout else vyper(layout) if layout else []


KNOWN = {hash_words(n): ("hash", n) for n in range(256)}


def study(code, build):
    """The hashes among the constants of the code that the compiler has computed: the slot of a mapping for a fixed key, such as the
    role of an administrator. The key stands in the code or in the sources, or it is small. What this adds to KNOWN is true for
    every code."""
    pushed = {x for _, name, x in disassemble(code) if name.startswith("push") and isinstance(x, int) and x >= 2**32}
    big, vyper = {x for x in pushed if x >= 2**192}, build.get("compiler", {}).get("name")
    roots = sorted({t["root"] for t in declared(build) if any(s[0] == "map" for s in t["steps"])} or range(32))
    found = {h for h in big if len(KNOWN.get(h, ())) == 3}
    if len(big) > len(found):
        for key, root in itertools.product(sorted(pushed | {*range(32)} | {*build.get("constants", ())}), roots):
            for words in ((root, key),) if vyper == "vyper" else ((key, root),) if vyper else ((key, root), (root, key)):
                if (h := hash_words(*words)) in big:
                    KNOWN[h] = ("hash", *words)
                    found.add(h)
    return sorted(found)


def opened(slot, starts):
    """The slot with what the compiler has computed before: the hash of a small slot as a hash, and a loop variable that does
    not begin at zero as its first value and the distance from there."""
    c, parts = term.linear(slot)
    for t in [t for t in parts if t[0] == "phi" and starts.get(t)]:
        slot = term.add(slot, term.scale(starts[t], parts[t]))
    c = term.linear(slot)[0]
    near = next((h for h in KNOWN if 0 <= c-h < 2**64), None) if c >= 2**64 else None
    if near is not None:
        slot = term.add(term.add(slot, near, -1), KNOWN[near])
    for t, k in term.linear(slot)[1].items():       # the same inside of a hash
        if t[0] == "hash" and (new := ("hash", *(opened(x, {}) for x in t[1:]))) != t:
            slot = term.add(term.add(slot, term.scale(t, k), -1), term.scale(new, k))
    return slot


def accesses(tree):
    """All reads and writes of a tree: (kind, pc, slot, value)."""
    starts = {}
    for b in nodes(tree):
        if b.end[0] == "loop":
            for i, x in enumerate(b.end[1].start.values()):
                starts["phi", b.end[1].number, i] = opened(x, starts)
        for x in b.steps:
            if x[0] == "read" and x[2][0] in ("load", "tload"):
                yield x[2][0], x[1], opened(x[2][2], starts), x[2]
            elif x[0] in ("store", "tstore"):
                yield x[0], x[1], opened(x[2], starts), x[3]


def match(tables, slot, way=None):
    """The tables that share this slot, and its keys."""
    found, with_ = [], ()
    for t in tables:
        k = keys(slot, t)
        if k is not None and (not found or k == with_):
            found.append(t)
            with_ = k
    return found, with_


def terms(tree):
    """All words that a tree has something to do with, each with its parts."""
    todo, seen = [y for b in nodes(tree) for x in (*b.steps, b.end) for y in x if isinstance(y, tuple)], set()
    while todo:
        x = todo.pop()
        if id(x) not in seen:
            seen.add(id(x))
            if x and isinstance(x[0], str):
                yield x
            todo += [y for y in x if isinstance(y, tuple)]


def cut(x):
    """The word that a mask or a shift takes some bits out of, the first bit and their number, or None."""
    if x[0] == "and" and isinstance(x[1], int):
        m, y = x[1], x[2]
        z = (m & -m).bit_length()-1
        n = term.low(m >> z)
        if n is None or z and m >> 255:     # what a write keeps of the old word
            m ^= term.MAX
            z = (m & -m).bit_length()-1
            n = term.low(m >> z)
        if n and y[0] == "shr" and isinstance(y[1], int) and not z:
            return y[2], y[1], min(n, 256-y[1])
        return (y, z, n) if n else None
    if x[0] == "shr" and isinstance(x[1], int):
        return x[2], x[1], 256-x[1]
    return None


def travels(i):
    """The type of an argument as signatures write it. The ABI calls a struct `tuple` and has its fields apart."""
    return f"({','.join(map(travels, i['components']))}){i['type'][5:]}" if i["type"].startswith("tuple") else i["type"]


def spelt(m):
    """The signature of a method, an event or an error of the ABI."""
    return f"{m.get('name')}({','.join(map(travels, m.get('inputs', ())))})"


def getters(build, trees):
    """What the views of the ABI show: slot, first bit, number of bits, name, type, the types of the keys, and the method with the
    number of the result."""
    from .memory import Memory, word
    for m in build.get("abi", []):
        if m.get("type") != "function" or m.get("stateMutability") not in ("view", "pure"):
            continue
        signature = spelt(m)
        tree = trees.get(signature)
        ends, wrote = [], False
        for b in nodes(tree) if tree else ():
            wrote |= any(x[0] != "read" for x in b.steps)
            ends += [b.end[1]] if b.end[0] == "return" else []
        outs = m["outputs"]
        if len(outs) == 1:
            outs = [{**o, "name": o["name"] or str(i)} for i, o in enumerate(outs[0]["components"])] if "components" in outs[0] else [{**outs[0], "name": ""}]
        if len(ends) != 1 or wrote:
            continue
        said = Memory()
        said.write(0, ends[0])
        for i, o in enumerate(outs):
            x = word(said.read(32*i, 32))
            while o["type"] == "bool" and isinstance(x, tuple) and x[0] == "iszero" and isinstance(x[1], tuple) and x[1][0] == "iszero":
                x = x[1][1]     # any other value than zero is shown as one
            if isinstance(x, tuple):
                y, z, n = (cut(x) or (x, 0, 256)) if x[0] != "load" else (x, 0, 256)
                yield y, z, n, m["name"] + (f".{o['name'] or i}" if o["name"] or len(outs) > 1 else ""), o["type"], tuple(k["type"] for k in m["inputs"]), (signature, i)


def tables(build, trees, way):
    """The declared tables and those that only the code shows. What the compiler does not name gets the name of its getter.
    TREES has the tree of each signature."""
    trees = trees if isinstance(trees, dict) else dict(enumerate(trees))
    out, found, parts, people = declared(build), {}, {}, set()
    structs = [t for t in out if t["type"].isidentifier() and not t["type"][0].islower() and t.get("slots", 1) != 1]
    out = [t for t in out if t not in structs]
    for tree in trees.values():
        for kind, _, slot, _ in accesses(tree):
            if kind[0] == "t" or match(out, slot)[0]:
                continue
            near = next(((s, k, d) for s in structs for d in range(s.get("slots") or 64) if (k := keys(term.add(slot, d, -1), s)) is not None), None)
            p = (near[0]["root"], near[0]["steps"], near[1], near[0]["offset"]+near[2]) if near else path(slot, way)
            if p:
                at = (p[0], p[1], p[3]) if p[1] else (p[0], (), 0)
                found[at] = near[0]["name"] if near else None, len(p[2])
                people |= {(at, i) for i, k in enumerate(p[2]) if isinstance(k, tuple) and (k[0] in ("caller", "self") or term.bits(k) == 160)}
    # A slot that the caller names, as in `extSloads`, belongs to no table: from slot 0 on it reaches all others.
    taken = {t["root"]+t.get("offset", 0) for t in out if not t["steps"]}
    found = {at: x for at, x in found.items() if not (len(at[1]) == 1 and at[1][0][0] == "row" and at[1][0][2] is None and at[0]+at[2] in taken)}
    if found:
        whole = set()
        for tree in trees.values():
            for x in terms(tree):
                c = cut(x)
                if c and c[0][0] == "load":
                    parts.setdefault(c[0][2], set()).add(c[1:])
                whole |= {y[2] for y in x[1:] if isinstance(y, tuple) and y and y[0] == "load" and not c}
    for (root, steps, off), (name, n) in sorted(found.items(), key=repr):
        t = dict(root=root, steps=steps, offset=off, found=True)
        cuts = set()
        for slot, some in parts.items():
            if keys(slot, t) is not None:
                cuts |= {(0, 256)} if slot in whole else some
        t["near"] = name
        name = f"{name}.{off}" if name else f"slot_{root}" if not steps else f"table_{root}" + (f".{off}" if off else "")
        kinds, used = tuple("address" if ((root, steps, off), i) in people else "uint256" for i in range(n)), []
        for z, bits in sorted(cuts, key=lambda c: (c[1], c[0])) or [(0, 256)]:
            if all(z+bits <= a or a+b <= z for a, b in used):
                used.append((z, bits))
        for z, bits in sorted(used):
            out.append(t | dict(name=name + (f"_{z}" if len(used) > 1 else ""), type="address" if bits == 160 else "bool" if bits == 1 else f"uint{-(-bits//8)*8}",
                                shift=z, bits=bits, keys=kinds))
    for t in out:       # a struct with a single word that nobody splits is a contract
        if t.get("near") and t["name"] == t["near"]+".0" and sum(u.get("near") == t["near"] for u in out) == 1:
            t.update(name=t["near"], type="address")
    strings(out, build, trees)
    named = set()
    for x, z, bits, name, type, kinds, by in getters(build, trees):
        if x[0] != "load":
            continue
        some, with_ = match(out, x[2])
        plain = tuple(k[2] if isinstance(k, tuple) and k[0] == "and" and isinstance(k[1], int) else k for k in with_)
        if plain != tuple(("calldataload", 4+32*i) for i in range(len(kinds))):
            continue
        for t in some:
            if t["shift"] == z:
                t.setdefault("shown", []).append(by)
        for t in some:
            if t.get("found") and t["shift"] == z and id(t) not in named and not t["type"].lower().startswith(("string", "bytes[")) and not any(u["name"] == name for u in out):
                named.add(id(t))
                base, _, last = name.partition(".")
                t.update(name=(t.get("near") or base) + (f".{last}" if last else ""), type=type, keys=kinds)
    return out


def strings(tables, build, trees):
    """A view that returns one string shows which of the tables that only the code knows are its length and its words."""
    for m in build.get("abi", []):
        signature = spelt(m)
        if m.get("type") != "function" or [o["type"] for o in m["outputs"]] not in (["string"], ["bytes"]) or signature not in trees:
            continue
        slots = [slot for kind, _, slot, _ in accesses(trees[signature]) if kind == "load"]
        head = match(tables, slots[0])[0] if slots else []
        if len(head) != 1 or not head[0].get("found") or (head[0]["shift"], head[0]["bits"]) != (0, 256) and any(t is not head[0] and place(t) == place(head[0]) for t in tables):
            continue
        head, rest = head[0], [t for slot in slots for t in match(tables, slot)[0]]
        if head["steps"][-1:] == (("list", 1),) and all(t is head for t in rest) and sorted({match(tables, slot)[1][-1:] for slot in slots}) == [(i,) for i in range(len(slots))] != [(0,)]:
            # Vyper up to 0.2.12 puts a text behind the hash of its place, the length first.
            tables[:] = [t for t in tables if t is head or place(t)[:2] != place(head)[:2] or not 0 <= t["offset"]-head["offset"] < len(slots)]
            tables.append(head | dict(name=f"{m['name']}_words", type="bytes32", of=m["name"], steps=head["steps"][:-1] + (("hash", 1), ("field", head["offset"]+1), ("row", 1, len(slots)-1)), offset=0))
            head.update(name=m["name"], type=f"{m['outputs'][0]['type'].capitalize()}[{32*(len(slots)-1)}]", steps=head["steps"][:-1] + (("hash", 1),), keys=head["keys"][:-1])
            continue
        rest = list({id(t): t for t in rest if t is not head}.values())
        behind = head["steps"] + field(head["offset"]) if head["steps"] else (), head["root"] + (0 if head["steps"] else head["offset"])
        if any(not t.get("found") or t["type"] == "address" or not (
                (t["steps"], t["root"], t["offset"]) == (behind[0] + (("list", 1),), behind[1], 0) or t["steps"] == head["steps"] and
                0 < t["root"] + t["offset"] - head["root"] - head["offset"] <= len(rest)) for t in rest):
            continue
        head.update(name=m["name"], type=m["outputs"][0]["type"], shift=0, bits=256, keys=tuple(i["type"] for i in m["inputs"]))
        words = dict(name=f"{m['name']}_words", type="bytes32", of=m["name"])
        apart = [t for t in rest if t["steps"] == head["steps"]]
        if apart:       # the words behind the length, one after the other, as a compiler that names them would show them
            root, steps = (head["root"], head["steps"] + field(head["offset"]+1)) if head["steps"] else (head["root"]+head["offset"]+1, ())
            tables.append(head | words | dict(root=root, steps=steps + (("row", 1, len(apart)),), offset=0, keys=head["keys"] + ("uint256",)))
            tables[:] = [t for t in tables if not any(t is x for x in apart)]
            head["type"] = f"{'String' if head['type'] == 'string' else 'Bytes'}[{32*len(apart)}]"
        for t in rest:
            t.update(words)


def place(t):
    return t["root"], t["steps"], t["offset"]


# Values that the constructor puts into the code

def fixed(build):
    """The immutables: key -> name, type, places in the code or the distance behind it."""
    out = {}
    names = {str(f["id"]): name[1:].rpartition("_")[0] for name, f in ((build.get("runtime") or {}).get("functions") or {}).items()
             if isinstance(f, dict) and f.get("id") is not None and name.startswith("@")}
    for k, places in ((build.get("runtime") or {}).get("immutables") or {}).items():
        out[k] = {"name": names.get(k, f"fixed_{k}"), "type": "uint256", "places": [[p["start"], p["length"]] for p in places], "behind": None}
    for name, x in ((build.get("storageLayout") or {}).get("code_layout") or {}).items():
        out[name] = {"name": name, "type": "address" if x["type"][0].isupper() else x["type"], "places": [], "behind": x["offset"], "size": x["length"]}
    return out


def christen(rows, build, trees):
    """The names and types that getters give to immutables."""
    for x, _, _, name, type, kinds, _ in getters(build, trees):
        if x[0] == "fixed" and not kinds and rows[x[1]]["name"] in (name, x[1], f"fixed_{x[1]}"):
            rows[x[1]].update(name=name, type=type)
    return rows
