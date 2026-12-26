"""Storage tables of compiled code: what the layout of the compiler says, and what the code itself does.

A table is a path from a literal slot. {"map": "key-slot"} is keccak(key . here), as in Solidity, {"map": "slot-key"} is
keccak(here . key), as in Vyper, {"list": n} is keccak(here) + n*i, {"row": n, "size": m} is here + n*i for i < m, and
{"field": k} is here + k. The fields stand behind each other from the end of the path on.
"""
from . import term


def path(slot, order="key-slot"):
    """The root, the steps, the keys and the distance of a slot, or None. ORDER decides where a hash of two words has its
    table if both could be it."""
    c, parts = term.linear(slot)
    if not parts:
        return slot, (), (), 0
    hashed = [(t, k) for t, k in parts.items() if t[0] == "hash" and k == 1]
    if len(hashed) != 1:
        return None
    (h, _), rest = hashed[0], {t: k for t, k in parts.items() if t is not hashed[0][0]}
    if len(h) == 2:         # the elements of a list
        inner = path(h[1], order)
        if inner is None:
            return None
        root, steps, keys, off = inner
        steps += ((("field", off),) if off else ())
        stride = next(iter(rest.values())) if len(rest) == 1 else 1
        # A constant index cannot be told from a field, so it counts as one.
        return root, steps + (("list", stride),), keys + (term.total(0, {t: 1 for t in rest}),), term.signed(c)
    if rest:
        return None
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
    steps += ((("field", off),) if off else ()) + (("map", way[0]),)
    return root, steps, keys + (way[2],), term.signed(c)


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


def solidity(layout):
    """The tables of a storage layout of solc."""
    types, out = layout["types"], []

    def walk(name, slot, offset, kind, root, steps, keys):
        t = types[kind]
        n = int(t["numberOfBytes"])
        if t["encoding"] == "mapping":
            key = types[t["key"]]
            here = steps + ((("field", slot),) if slot else ()) if steps else steps
            walk(name, 0, 0, t["value"], root if steps else root+slot, here + (("map", "key-slot"),), keys + (key["label"],))
        elif t["encoding"] == "dynamic_array":
            out.append(dict(name=f"{name}.length", type="uint256", offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
            here = steps + ((("field", slot),) if slot else ()) if steps else steps
            stride = -(-int(types[t["base"]]["numberOfBytes"]) // 32)
            walk(name, 0, 0, t["base"], root if steps else root+slot, here + (("list", stride),), keys + ("uint256",))
        elif t["encoding"] == "bytes":
            out.append(dict(name=name, type=t["label"], offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
        elif "members" in t:
            for m in t["members"]:
                walk(f"{name}.{m['label']}", slot+int(m["slot"]), m["offset"], m["type"], root, steps, keys)
        elif "base" in t:       # an array of fixed length
            size = int(types[t["base"]]["numberOfBytes"])
            count = int(t["label"].rpartition("[")[2].rstrip("]"))
            for i in range(count):
                walk(f"{name}[{i}]", slot + (i*size//32 if size >= 32 else i//(32//size)), 0 if size >= 32 else i % (32//size)*size, t["base"],
                     root, steps, keys)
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


def vyper(layout):
    """The tables of a storage layout of Vyper. It names a struct without its fields, and each field has a slot of its own."""
    out = []

    def walk(name, slot, kind, root, steps, keys, n):
        if kind.startswith("HashMap["):
            key, value = comma(kind[len("HashMap["):-1])
            walk(name, 0, value, root if steps else root+slot, steps + (("map", "slot-key"),), keys + (key,), None)
        elif n is None and not kind[0].islower() or n is not None and n > 1:
            out.append(dict(name=name, type=kind, offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys, slots=n))
        else:
            out.append(dict(name=name, type=kind, offset=slot, shift=0, bits=256, root=root, steps=steps, keys=keys))
    for area in ("storage_layout", "transient_storage_layout"):
        for name, x in layout.get(area, {}).items():
            if isinstance(x, dict) and "slot" in x and area == "storage_layout":
                walk(name, x["slot"], x["type"], 0, (), (), x.get("n_slots", 1))
    return out


def declared(build):
    layout = build.get("storageLayout") or {}
    return solidity(layout) if "storage" in layout else vyper(layout) if layout else []


def accesses(tree):
    """All reads and writes of a tree: (kind, pc, slot, value)."""
    todo = [tree]
    while todo:
        b = todo.pop()
        for x in b.steps:
            if x[0] == "read" and x[2][0] in ("load", "tload"):
                yield x[2][0], x[1], x[2][2], x[2]
            elif x[0] in ("store", "tstore"):
                yield x[0], x[1], x[2], x[3]
        todo += [y for y in b.end if hasattr(y, "steps")]


def match(tables, slot, way):
    """The tables that share this slot, and its keys."""
    p = path(slot, way)
    if p is None:
        return None, ()
    root, steps, keys, off = p
    if not steps:
        return [t for t in tables if not t["steps"] and t["root"]+t["offset"] == root], ()
    return [t for t in tables if (t["root"], t["steps"], t["offset"]) == (root, steps, off)], keys


def tables(build, trees, way):
    """The declared tables and those that only the code shows. A field without a name gets the one that a getter gives it."""
    out = declared(build)
    getters = {m["name"]: m["outputs"] for m in build.get("abi", []) if m.get("type") == "function"}
    found = {}
    for tree in trees:
        for kind, _, slot, _ in accesses(tree):
            if kind[0] == "t" or match(out, slot, way)[0]:
                continue
            p = path(slot, way)
            if p:
                found[p[0], p[1], p[3] if p[1] else 0] = p
    for (root, steps, off), p in sorted(found.items(), key=repr):
        near = next((t for t in out if t["steps"] == steps and t["root"] == root and t["offset"] == 0), None) if steps else None
        name = f"{near['name']}.{off}" if near else f"slot_{root}" if not steps else f"table_{root}" + (f".{off}" if off else "")
        out.append(dict(name=name, type="uint256", offset=off, shift=0, bits=256, root=root, steps=steps, keys=near["keys"] if near else
                        ("uint256",)*len(p[2]), found=True))
    for t in out:
        base, _, last = t["name"].rpartition(".")
        whole = last if not base else base
        fields = [x for x in out if x["name"] == whole or x["name"].startswith(whole+".")]
        given = getters.get(whole, [])
        if len(given) == 1:
            given = given[0].get("components", given)
        if len(given) == len(fields) > 1 and any(x.get("found") for x in fields):
            for x, o in zip(sorted(fields, key=lambda x: x["offset"]), given):
                x["name"], x["type"] = f"{whole}.{o['name'] or x['offset']}", o["type"]
    return out
