"""lift.json from compiled code, and the hints of a package from lift.json, link.json and a specification.

design/CoreHints.md has the format of the hints. Nobody has to trust any of these files.
"""
import hashlib
import json
import sys
from pathlib import Path

from ..core.evm import keccak, selector
from . import families, term, walk

FORMAT = "hence-lift/1"


def image(path):
    """A file with code. Compilers write it with or without 0x."""
    return bytes.fromhex(Path(path).read_text().strip().removeprefix("0x"))


def compiled(runtime, creation, build):
    """RUNTIME as the compiler has written it. An account has the immutables in its code, or behind it if it comes from Vyper."""
    if runtime in creation:
        return runtime
    code, rows = bytearray(runtime), families.fixed(build).values()
    for start, size in (p for x in rows for p in x["places"]):
        code[start:start+size] = bytes(size)
    code = bytes(code[:len(code)-max((x["behind"]+x["size"] for x in rows if x["behind"] is not None), default=0)])
    return code if code in creation else runtime


def about(code):
    return {"size": len(code), "sha256": hashlib.sha256(code).hexdigest()}


def memory(size):
    words = (size+31)//32
    return 3*words + words*words//512


def price(b, size=0, known=None):
    """The most gas from here on, or None if it has no bound. SIZE is the memory so far."""
    known, size, e = {} if known is None else known, max(size, b.size), b.end
    if (id(b), size) not in known:
        ends = [price(x, size, known) for x in e if isinstance(x, walk.Block)] or [memory(size)]
        known[id(b), size] = None if None in ends or b.free or e[0] in ("loop", "again") else b.gas + max(ends)
    return known[id(b), size]


nodes = walk.nodes


def fails(b):
    """Whether every way from here on fails."""
    return all(x.end[0] in ("revert", "invalid", "if", "join") for x in nodes(b))


def reason(pieces):
    """What a revert says."""
    if not pieces:
        return "empty"
    data = b"".join(p for p in pieces if isinstance(p, bytes))
    whole = len(pieces) == 1 and isinstance(pieces[0], bytes)
    if whole and len(data) == 36 and data[:4] == bytes.fromhex("4e487b71"):
        return {"panic": int.from_bytes(data[4:], "big")}
    first = pieces[0] if isinstance(pieces[0], bytes) else b""
    if first[:4] == bytes.fromhex("08c379a0") and len(first) >= 68:
        n = int.from_bytes(first[36:68], "big")
        if whole or len(first) >= 68+n:     # behind the text there can be memory that nobody has written
            try:
                return {"text": first[68:68+n].decode()}
            except UnicodeDecodeError:
                return "unknown"
    if all(not isinstance(p, bytes) and p[0] == "reply" for p in pieces):
        return {"reply": pieces[0][1]}
    if isinstance(pieces[0], bytes) and len(pieces[0]) >= 4:
        return {"error": "0x"+pieces[0][:4].hex()}
    return "unknown"


def idle(w, known, receive=None):
    """Estimate the gas for calls outside the ABI. Probe selector neighbours, table indices and short calldata.
    Only suggest receive any() when all of them have the same effects as the empty call. The checker must
    still prove the dispatch and gas bound on arbitrary calldata.
    """
    probes = {0, 2**32-1, *range(256)} | {(s+d) % 2**32 for s in known for d in (-1, 1)}
    out = {"idle": None} if receive is None else {"idle": price(receive), "others": None}
    matches = receive is not None
    try:
        gas = out["idle"] if matches else price(w.run(data=False))
        if gas is None:
            return out
        for how in [*({"selector": s} for s in sorted(probes-known)), *({"selector": s << 8, "brief": True} for s in range(256))]:
            tree = w.run(**how)
            if (cost := price(tree)) is None:
                return out
            gas = max(gas, cost)
            if receive is None and not fails(tree):
                break
            matches = matches and walk.same(receive, tree)
    except walk.Lost:
        return out
    out["idle" if receive is None else "others"] = gas
    if matches:
        out["any"] = True
    return out


def paid(tree):
    """Whether a call with ether can come to an end that is no failure. A constructor of Vyper looks at its arguments first."""
    todo, seen = [tree], set()
    while todo:
        b = todo.pop()
        if id(b) in seen:
            continue
        seen.add(id(b))
        c, ways = b.end[1] if b.end[0] == "if" else (), [x for x in b.end if isinstance(x, walk.Block)]
        if c == ("callvalue",) or c and c[0] == "or" and ("callvalue",) in c:
            todo.append(b.end[2])
        elif c == ("iszero", ("callvalue",)):
            todo.append(b.end[3])
        elif ways:
            todo += ways
        elif b.end[0] in ("return", "stop"):
            return True
    return False


def again(run):
    """RUN(texts, olds) with a memory. A draft is written more than once, and each time it asks for the same walks."""
    done = {}

    def walked(texts, olds):
        key = frozenset(texts.items()), frozenset(olds.items())
        if key not in done:
            try:
                done[key] = run(texts, olds)
            except walk.Lost as e:
                done[key] = e
        if isinstance(done[key], walk.Lost):
            raise done[key]
        return done[key]
    return walked


def constructor(creation, build, walker=walk.Walk):
    """The tree of the constructor. It may use a fixed key that no method has, whose hash the compiler has computed as well."""
    families.study(creation, build)
    tree = walker(creation, creation=True).run(None)
    tree.again = again(lambda texts, olds: walker(creation, creation=True, texts=texts).run(None))
    return tree


def lift(runtime, build, walker=walk.Walk, first=None):
    """What is in lift.json, the tree of each method, the tables and the order of the hashes. FIRST is the tree of the constructor."""
    rows = families.fixed(build)
    folded = families.study(runtime, build)
    methods = []
    known = {s: int(x, 16) for s, x in build.get("methods", {}).items()}
    if not known:
        known = {f"0x{x:08x}": x for x in sorted(walk.constants(runtime))}
    abi = {families.spelt(m): m for m in build.get("abi", []) if m.get("type") == "function"}

    def follow(still):
        """The trees, and those that read none of the numbers from the constructor, for the names: getters are known by what they load."""
        w, plain = walker(runtime, fixed=rows, still=still), walker(runtime, fixed=rows)
        trees, bare, problems = {}, {}, []
        for signature, x in known.items():
            w.used = False
            try:
                trees[signature] = w.run(x)
                trees[signature].again = again(lambda texts, olds, x=x: walker(runtime, fixed=rows, still=still, texts=texts, olds=olds).run(x))
                bare[signature] = plain.run(x) if w.used else trees[signature]
            except walk.Lost as e:
                if signature not in trees:
                    problems.append({"method": signature, "pc": e.pc, "why": e.why})
        if not fails(empty := w.run(None, data=False)):
            trees["receive()"] = bare["receive()"] = empty
        return w, trees, bare, problems
    # Words that nobody changes end the loops that depend on them. So they are assumed first and then compared with what the methods write.
    still = families.still(first, {})
    while True:
        w, trees, bare, problems = follow(still)
        less = {} if problems else families.still(first, trees) if still else still
        if less == still:
            break
        still = less
    way = families.order([a[2] for t in bare.values() for a in families.accesses(t)])
    tables = families.tables(build, bare, way)
    families.christen(rows, build, bare)
    reverts, calls, heads = {}, {}, []
    for signature, t in trees.items():
        all_ = list(nodes(t))
        methods.append({"signature": signature, "selector": f"0x{known[signature]:08x}" if signature in known else None, "gas": price(t),
                        "paths": sum(b.end[0] not in ("if", "loop", "join") for b in all_),
                        "payable": paid(t),
                        **({"view": abi[signature].get("stateMutability") in ("view", "pure")} if signature in abi else {})})
        for b in all_:
            if b.end[0] == "revert":
                why = reason(b.end[1])
                reverts[b.last, json.dumps(why), signature] = {"pc": b.last, "data": why, "method": signature}
            if b.end[0] == "loop":
                head = b.end[1]
                heads.append({"id": f"{signature}/loop@{head.pc}", "pc": head.pc, "kind": "loop", "method": signature, "depth": head.depth,
                              "vars": [{"name": f"v{i}", "at": [p[0], *([p[1]] if p[0] == "stack" else [term.show(p[1]) if p[1] != 0 else 0, p[2]])][:2]
                                        if p[0] == "stack" else ["memory", p[2]]} for i, p in enumerate(head.places)],
                              "start": [term.show(v) for v in head.start.values()]})
            for s in b.steps:
                if s[0] in ("call", "create"):
                    calls[s[1]] = {"pc": s[1], "kind": s[2][0], "method": signature}
        for kind, pc, slot, _ in families.accesses(bare.get(signature, t)):
            m, _ = families.match(tables, slot, way)
            if kind[0] != "t" and not m:
                problems.append({"method": signature, "pc": pc, "why": f"no table has the slot {term.show(slot)}"})
            for x in m or ():
                x.setdefault("writes" if kind == "store" else "reads", set()).add(pc)
    # A lock in the transient storage. The bytes behind the code can look like its instructions, so only what runs counts.
    brief = sorted({slot for t in trees.values() for (kind, _, slot, _) in families.accesses(t) if kind[0] == "t" and isinstance(slot, int)})
    out = {"format": FORMAT, "transient": brief, "runtime": about(runtime), "methods": methods, **idle(w, set(known.values()), trees.get("receive()")),
           "unreached": [] if problems else sorted(w.dests-w.reached),
           "tables": [{**{k: t[k] for k in ("name", "type", "root", "offset", "shift", "bits")}, "steps": [step(x) for x in t["steps"]],
                       "keys": list(t["keys"]), "reads": sorted(t.get("reads", ())), "writes": sorted(t.get("writes", ())), "shown": [list(x) for x in t.get("shown", ())]} for t in tables],
           "fixed": [{"key": k, **x} for k, x in rows.items()], "still": [[hex(s), hex(v)] for s, v in sorted(still.items())],
           "heads": heads, "counted": sorted(w.counted), "reverts": sorted(reverts.values(), key=lambda r: (r["pc"], r["method"])), "calls": sorted(calls.values(), key=lambda c: c["pc"]),
           "folded": [[hex(h), *map(hex, families.KNOWN[h][1:])] for h in folded], "problems": problems}
    return out, trees, tables, way


def step(s):
    return {"row": s[1], "size": s[2]} if s[0] == "row" else {s[0]: s[1]}


# Hints

# Texts that contracts compute their large slots from. The checker believes in such a slot only together with its text.
TEXTS = {"erc1967": [f"eip1967.proxy.{x}" for x in ("implementation", "admin", "beacon", "rollback")],
         "keccak": ["org.zeppelinos.proxy.implementation", "PROXIABLE"],
         "erc7201": [f"openzeppelin.storage.{x}" for x in (
             "Initializable", "Ownable", "Ownable2Step", "AccessControl", "AccessControlEnumerable", "AccessControlDefaultAdminRules", "AccessManaged",
             "Pausable", "ReentrancyGuard", "Nonces", "EIP712", "Votes", "ERC20", "ERC20Capped", "ERC20Wrapper", "ERC4626", "ERC721",
             "ERC721Enumerable", "ERC721URIStorage", "ERC1155", "ERC1155Supply", "ERC1155URIStorage")]}


def named(slot):
    """The slot as the hints have it: a number, or a text and what is added to its slot. Unknown large ones stay numbers, and the checker
    refuses them."""
    for kind, texts in TEXTS.items() if slot >= 2**128 else ():
        for text in texts:
            at = int.from_bytes(keccak(text.encode())) - (kind != "keccak")
            if kind == "erc7201":
                at = int.from_bytes(keccak(at.to_bytes(32))) >> 8 << 8
            if at <= slot < at + 2**16:
                return {kind: text, **({"plus": slot-at} if slot > at else {})}
    return slot


class Unlinked(Exception):
    pass


def seat(proxy):
    """Where the address of the other code stands in a proxy: a number of its code, or `("slot", k)`. Every way through it has to agree."""
    found = set()
    try:
        w = walk.Walk(proxy, fixed={})
        for t in (w.run(0x12345678), w.run(None, data=False)):
            for s in (s for b in nodes(t) for s in b.steps if s[0] == "call" and s[2][0] == "delegatecall"):
                to = s[3]
                if isinstance(to, tuple) and to[0] == "and" and to[1] == 2**160-1:
                    to = to[2]
                found.add(to if isinstance(to, int) else ("slot", to[2]) if to[0] == "load" and isinstance(to[2], int) else None)
    except walk.Lost as e:
        raise Unlinked(f"the proxy, pc {e.pc}: {e.why}") from e
    if len(found) != 1 or None in found:
        raise Unlinked("the proxy does not take the address of the other code from its own code or from a literal slot")
    return found.pop()


def entries(lifted, spec, link, slot=None):
    """The layout and the place of each table of the specification. SLOT is where a proxy in front of the code has the address."""
    given, rows, places, seen, behind = link.get("tables", {}), [], {}, {}, []
    # A view of the specification that shows a table shows the same one in the code.
    views = {}
    for m in spec["methods"]:
        b = m.get("body", ())
        if b and b[-1]["op"] == "return" and all(s["op"] == "require" for s in b[:-1]):
            for i, v in enumerate(b[-1]["values"]):
                if isinstance(v, list) and v[0] == "read" and v[2] == [["var", k] for k in range(len(m["inputs"]))]:
                    views.setdefault(v[1], set()).add((m["signature"], i))
    for t in spec["tables"]:
        name = t["name"]
        wanted = given.get(name, name.replace("_.", ".").rstrip("_"))     # a draft adds _ to a name that the language keeps
        found = [x for x in lifted["tables"] if x["name"] == wanted]
        if name not in given:
            found = [x for x in lifted["tables"] if views.get(name, set()) & {tuple(y) for y in x.get("shown", ())}] or found
        if not found and name not in given:     # Account.count stands in the table count, and Position.amount in positions.amount
            last = name.rpartition(".")[2]
            found = [x for x in lifted["tables"] if len(x["keys"]) == len(t["keys"]) and (x["name"] == last or x["name"].endswith("."+last))] or \
                [x for x in lifted["tables"] if x["name"].replace(".", "_") == wanted]
        fixed = [x for x in lifted.get("fixed", ()) if x["name"] == wanted]
        if not found and len(fixed) == 1 and not t["keys"]:     # a value in the code
            places[name] = {"code": fixed[0]["places"]} if fixed[0]["behind"] is None else {"behind": fixed[0]["behind"]}
            continue
        if not found and slot is not None and not t["keys"]:    # the code itself may read this slot, or not know it
            found = [x for x in lifted["tables"] if x["root"]+x["offset"] == slot and not x["steps"]] or \
                [{"name": name, "root": slot, "offset": 0, "shift": 0, "bits": 160, "steps": [], "keys": []}]
            slot = None
        if len(found) != 1:
            raise Unlinked(f"{name}: " + ("several tables fit: " + ", ".join(x["name"] for x in found) if found else f"the code has no table {wanted}")
                           + ". Name one under tables in link.json")
        x = found[0]
        if len(x["keys"]) != len(t["keys"]):
            raise Unlinked(f"{name} has {len(t['keys'])} keys, and {x['name']} of the code has {len(x['keys'])}")
        key = x["root"], json.dumps(x["steps"])
        if key not in seen:
            seen[key] = len(rows)
            rows.append({"root": x["root"], "steps": x["steps"], "offsets": []})
        row = rows[seen[key]]

        def put(offset, **more):
            if offset not in row["offsets"]:
                row["offsets"].append(offset)
            return {"entry": seen[key], "field": row["offsets"].index(offset), **more}
        if isinstance(t["value"], list) and t["value"][0] == "text":
            # Only Vyper has the first word of a text in the slot behind its length. An ABI calls both `string`.
            apart = any(y["name"] == f"{x['name']}_words" and "row" in y["steps"][-1] for y in lifted["tables"])
            if x["type"] in ("string", "bytes") and not apart:
                places[name] = put(x["offset"], part="head")
                if t["value"][1] > 31:      # the words of a longer one stand behind the hash of its slot
                    behind.append((name, x, (t["value"][1]+31)//32))
            else:       # Vyper keeps the length and then the words
                places[f"{name}.length"] = put(x["offset"])
                places |= {f"{name}.{i}": put(x["offset"]+1+i) for i in range((t["value"][1]+31)//32)}
            continue
        places[name] = put(x["offset"], shift=x["shift"], bits=x["bits"])
    out = []
    for r in rows:
        if not r["steps"]:
            out.append({"scalar": [named(r["root"]+o) for o in r["offsets"]]})
        else:
            fields = max(r["offsets"])+1
            for name, p in places.items():
                if "entry" in p and rows[p["entry"]] is r:
                    p["field"] = r["offsets"][p["field"]]
            out.append({"root": named(r["root"]), "steps": r["steps"], "fields": fields})
    for name, x, size in behind:
        at = x["steps"] + [{"field": x["offset"]}] if x["steps"] and x["offset"] else x["steps"]
        root = x["root"] if x["steps"] else x["root"]+x["offset"]
        places[f"{name}.words"] = {"entry": len(out), "field": 0, "part": "long"}
        out.append({"root": named(root), "steps": at + [{"list": 1, "size": size}], "fields": 1})
    return {"entries": out, "tagBytes": 32, "fieldBits": 0}, places


def hints(lifted, spec, link, runtime, creation, proxy=None):
    """hints.json for this specification. With PROXY the account has these bytes, and RUNTIME stands at the address that they name."""
    place = seat(proxy) if proxy else None
    layout, places = entries(lifted, spec, link, place[1] if isinstance(place, tuple) else None)
    # A hash that the compiler has computed for a fixed key: the checker gets its input, the words in the order of the hash.
    if lifted.get("folded"):
        layout["named"] = [{"words": words} for _, *words in lifted["folded"]]
    gas = {m["signature"]: m["gas"] for m in lifted["methods"]} | link.get("gas", {})
    methods = []
    for m in spec["methods"]:
        if m["signature"] not in gas:
            raise Unlinked(f"the code has no method {m['signature']}")
        methods.append({"name": m["name"], "signature": m["signature"], "selector": f"0x{selector(m['signature']):08x}", "gas": {"max": gas[m["signature"]]}})
    if spec.get("any") and lifted.get("others"):
        gas["receive()"] = max(gas.get("receive()", 0), lifted["others"])
    known = {m["signature"] for m in methods} | ({"receive()"} if spec.get("receive") else set())
    extra = [s for s in gas if s not in known]
    if extra:
        raise Unlinked("the specification lacks " + ", ".join(extra))
    fixed = {i["rule"][1][1][1] for i in spec.get("invariants", ()) if i["rule"][0] == "holds" and i["rule"][1][0] == "eq" and i["rule"][1][1][0] == "read"
             and isinstance(i["rule"][1][2], int)}
    still = {int(s, 16) for s, _ in lifted.get("still", ())}
    for name, p in places.items():
        # A slot named by a text, such as that of a proxy, is no number here.
        if ("entry" in p and "scalar" in (row := layout["entries"][p["entry"]]) and isinstance(slot := row["scalar"][p["field"]], int) and slot in still
                and name.partition(".")[0] not in fixed):
            print(f"  {name} never changes after the creation. Without `invariant {name} == ...` the checker does not know this, and loops over it have no end", file=sys.stderr)
    where = creation.find(proxy or runtime)
    if where < 0:
        raise Unlinked("creation.hex does not contain the code in runtime.hex. If the code has immutables, build.json has to say where")
    return {"format": "hence-core-hints/1", "name": spec["name"], "runtime": about(proxy or runtime), **({"implementation": about(runtime)} if proxy else {}),
            "creation": about(creation) | {"runtimeOffset": where, "argsOffset": len(creation)}, "layout": layout, "places": places,
            "methods": methods, "idle": link.get("idle", lifted["idle"]), "cuts": link.get("cuts", []), "loops": link.get("loops", []), "counted": sorted({*lifted.get("counted", []), *link.get("counted", [])}), "functions": [],
            "lock": link.get("lock", {"slot": lifted["transient"][0], "windows": []} if lifted["transient"] else None),
            "calls": lifted["calls"], "lines": [], **({"receive": {"gas": {"max": gas["receive()"]}}} if "receive()" in gas else {}), **({"example": link["example"]} if "example" in link else {})}
