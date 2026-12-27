"""Compare a draft with the bytes that it describes, on Anvil. Used by `hence import`.

Before every call the state of the draft is read from the storage of the bytes, so each call is judged alone and one
difference never causes another. A traced call tells the inputs of its hashes, which name the storage slots, the
branches that it took and the values that it compared. The next calls are chosen from these."""
from collections import Counter, defaultdict
from functools import cache
import json
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory
import time

import core_simulate as simulate
from core_simulate import spelled, words_of
from backend.core import chain, interp
from backend.core.evm import assemble, keccak, selector, topic
from backend.lift import families, files, found

MAX = 2**256-1
# Contracts that answer as they are told. The words of an answer stand at selector + i * 2^32, for i < 4, and at 4 * 2^32 what
# happens: 0 answers the words, 1 reverts, 2 answers nothing, 4 reverts with 100 bytes of the words, and 3 first calls its caller with the
# data at 6 * 2^32, whose length is at 5 * 2^32.
# That call gets an eighth of the gas, and with so little nobody calls back again.
OTHERS = {0x70CE1: "token", 0x70CE2: "other"}
HOW, SIZE, BACK = (i << 32 for i in (4, 5, 6))
TELLS = [b"\x64"+bytes([i, 0, 0, 0, 0])+b"\x81\x01\x54\x60"+bytes([32*i])+b"\x52" for i in range(4)]
RESPONDER = assemble([b"\x5f\x35\x60\xe0\x1c", b"\x64\4\0\0\0\0\x81\x01\x54", b"\x80\x60\1\x14", ("ref", "fail"), b"\x57", b"\x80\x60\2\x14", ("ref", "empty"), b"\x57",
                      b"\x80\x60\4\x14", ("ref", "scold"), b"\x57",
                      b"\x60\3\x14\x5a\x62\x5b\x8d\x80\x10\x16", ("ref", "back"), b"\x57", ("label", "answer"),
                      *TELLS, b"\x60\x80\x5f\xf3", ("label", "scold"), b"\x50", *TELLS, b"\x60\x64\x5f\xfd",
                      ("label", "back"), *(b"\x64\6\0\0\0"+bytes([i])+b"\x54\x60"+bytes([32*i])+b"\x52" for i in range(4)),
                      b"\x5f\x5f\x64\5\0\0\0\0\x54\x5f\x5f\x33\x60\x08\x5a\x04\xf1\x50", ("ref", "answer"), b"\x56",
                      ("label", "fail"), b"\x5f\x5f\xfd", ("label", "empty"), b"\0"])[0]
PEOPLE = {0xA11CE: "alice", 0xB0B: "bob", 0xCA401: "carol", 0xDA7E: "dave"}
TRACER = """{h:[],j:[],c:[],e:{},p:0,o:0,fault:function(){},step:function(l,d){var o=l.op.toNumber();
if(l.contract.getAddress()[19]!==undefined&&toHex(l.contract.getAddress())!=='%s')return;
this.p=l.getPC();this.o=o;
if(o===0x57)this.j.push([l.getPC(),l.stack.peek(1).toString(16)==='0'?0:1]);
else if(o>=0x10&&o<=0x14)this.c.push([o,l.stack.peek(0).toString(16),l.stack.peek(1).toString(16)]);
else if(o===0x20){var a=parseInt(l.stack.peek(0).toString(16),16),n=parseInt(l.stack.peek(1).toString(16),16);
if(n===64||n===32)this.h.push(toHex(l.memory.slice(a,a+n)))}
else if((o>=0x30&&o<=0x33)||(o>=0x3a&&o<=0x4a&&o!==0x3d&&o!==0x3e&&o!==0x39&&o!==0x38)||o===0x54||o===0x5c||o>=0xf0&&o!==0xf3&&o!==0xfd&&o!==0xfe)this.e[o]=1;
},result:function(){return {p:this.p,o:this.o,h:this.h,j:this.j,c:this.c,e:Object.keys(this.e)}}}"""


def options(ap):
    ap.add_argument("--calls", type=int, default=600, help="random calls for the comparison, 600 without this")
    ap.add_argument("--seed", type=int, default=1)
    ap.set_defaults(fresh=False)
    ap.add_argument("--args", metavar="JSON", help="the arguments of the constructor, as a list")
    ap.add_argument("--prove", action="store_true", help="let `hence verify` check a complete draft without differences, and explain what it leaves open")
    ap.add_argument("--seconds", type=int, default=300, help="time for the proof, 300 without this")
    ap.add_argument("--jobs", type=int, default=2, help="processes for the proof, 2 without this")
    ap.add_argument("--json", action="store_true", help="print the report and nothing else")


# The encoding of the interface, for every type

def parts(t):
    """`T[3]` as (T, 3), `T[]` as (T, None)."""
    m = re.fullmatch(r"(.*)\[(\d*)\]", t["type"])
    return m and ({**t, "type": m[1]}, int(m[2]) if m[2] else None)


def dynamic(t):
    if p := parts(t):
        return p[1] is None or dynamic(p[0])
    return any(map(dynamic, t["components"])) if t["type"] == "tuple" else t["type"] in ("string", "bytes")


def encode(types, values):
    heads, tails = [], []
    for t, v in zip(types, values, strict=True):
        if p := parts(t):
            body = (b"" if p[1] is not None else interp.encode(len(v)))+encode([p[0]]*len(v), v)
        elif t["type"] == "tuple":
            body = encode(t["components"], v)
        elif t["type"] in ("string", "bytes"):
            body = interp.encode(len(v))+v+bytes(-len(v) % 32)
        else:
            body = interp.encode(v % 2**256)
        heads.append(None if dynamic(t) else body)
        tails.append(body)
    size = sum(32 if h is None else len(h) for h in heads)
    out, tail = b"", b""
    for h, body in zip(heads, tails):
        out += interp.encode(size+len(tail)) if h is None else h
        tail += body if h is None else b""
    return out+tail


def decode(types, data):
    """The values, and the length of the data that they use."""
    heads, out, at = [], [], 0
    for t in types:
        heads.append((t, int.from_bytes(data[at:at+32], "big") if dynamic(t) else at))
        at += 32 if dynamic(t) else len(encode([t], [blank(t)]))
    end = at
    for t, here in heads:
        inside = data[here:]
        size = 0
        if p := parts(t):
            size = 0 if p[1] is not None else 32
            many = p[1] if p[1] is not None else int.from_bytes(inside[:32], "big")
            if many > len(data):
                raise ValueError("a list is longer than its data")
            v, used = decode([p[0]]*many, inside[size:])
        elif t["type"] == "tuple":
            v, used = decode(t["components"], inside)
        elif dynamic(t):
            size, used = 32, int.from_bytes(inside[:32], "big")
            v, used = inside[32:32+used], used+31 & -32
        else:
            v, used = int.from_bytes(inside[:32], "big"), 32
        out.append(v)
        end = max(end, here+size+used)
    return out, end


def blank(t):
    if p := parts(t):
        return [blank(p[0])]*(p[1] or 0)
    return [blank(c) for c in t["components"]] if t["type"] == "tuple" else b"" if dynamic(t) else 0


def split(build, code, end=0):
    """Code from the chain ends with the arguments that it was created with. Gives the code without them, and them. The code of
    the contract ends at END in it."""
    if "arguments" in build:
        given = bytes.fromhex(build["arguments"].removeprefix("0x"))
        return code.removesuffix(given), given
    inputs = next((e["inputs"] for e in build["abi"] if e["type"] == "constructor"), [])
    for at in found.ends(code, end) if inputs else ():
        data = code[at:]
        try:
            if not data or encode(inputs, values := decode(inputs, data)[0]) == data and all(map(fits, inputs, values)):
                return code[:at], data
        except (ValueError, OverflowError, MemoryError):
            pass
    return code, b""


def fits(t, v):
    """Whether a value is not too large for its type."""
    if p := parts(t):
        return all(fits(p[0], x) for x in v)
    return all(map(fits, t["components"], v)) if t["type"] == "tuple" else not isinstance(v, int) or v < limit(t["type"])


def cut(t, v):
    """What code that does not check the bits above a value makes of it."""
    if p := parts(t):
        return [cut(p[0], x) for x in v]
    if t["type"] == "tuple":
        return [cut(c, x) for c, x in zip(t["components"], v)]
    return v if not isinstance(v, int) else min(v, 1) if t["type"] == "bool" else v % limit(t["type"])


def soiled(raw, dirty):
    """Arguments with the last byte missing, for -1, or with a bit above the value number DIRTY."""
    if dirty == -1:
        return raw[:-1]
    return raw if dirty is None or len(raw) < 32+32*dirty else raw[:32*dirty]+b"\1"+raw[1+32*dirty:]


def accepted(spec, inputs, raw, short="short"):
    """These arguments as the line `decodes` of the draft reads them, or None if it refuses them."""
    if any(map(dynamic, inputs)):
        raise Unjudged("odd calldata with a text or a list")
    decoding, size = spec.get("decoding", {}), len(encode(inputs, [blank(t) for t in inputs]))
    if len(raw) < size and not decoding.get(short):
        return None
    values = decode(inputs, raw.ljust(size, b"\0"))[0]
    return values if all(map(fits, inputs, values)) else [cut(t, v) for t, v in zip(inputs, values)] if decoding.get("wide") else None


def limit(kind):
    if m := re.fullmatch(r"uint(\d+)", kind):
        return 2**int(m[1])
    return {"address": 2**160, "bool": 2}.get(kind, 2**256)


@cache
def digest(raw):
    return int.from_bytes(keccak(raw), "big")


# The storage

class Store:
    """The words of one contract, read as fields of the draft. `places` has a path for each field, as in lift.json."""

    def __init__(self, places, flavour):
        self.words, self.hashes, self.places, self.flavour, self.known = {}, {}, places, flavour, {}
        # What the constructor wrote into the code: the field and its value.
        self.fixed = {}
        # An optimiser can put the hash of a literal slot into the code.
        self.learn([interp.encode(p["root"]) for p in places if p.get("steps") and p["steps"][0].keys() & {"list", "hash"}])

    def learn(self, preimages):
        for raw in preimages:
            self.hashes[digest(raw)] = raw

    def keys(self, at, steps, root):
        """The keys that lead to this slot, or None."""
        if not steps:
            return () if at == root else None
        *rest, step = steps
        if "field" in step:
            return self.keys(at-step["field"], rest, root)
        if "map" in step:
            pair = self.hashes.get(at, b"")
            if len(pair) != 64:
                return None
            a, b = interp.words(pair)
            key, at = (a, b) if step["map"] == "key-slot" else (b, a)
            before = self.keys(at, rest, root)
            return None if before is None else (*before, key)
        if "row" in step:
            if not rest:
                i, off = divmod(at-root, step["row"])
                return (i,) if not off and 0 <= i < (step["size"] or 2**32) else None
            for i in range(min(step["size"] or 64, 256)):
                before = self.keys(at-i*step["row"], rest, root)
                if before is not None:
                    return (*before, i)
            return None
        if "hash" in step:
            raw = self.hashes.get(at, b"")
            return self.keys(int.from_bytes(raw, "big"), rest, root) if len(raw) == 32 else None
        for start, raw in self.hashes.items():
            if len(raw) == 32 and 0 <= at-start < 2**64 and (at-start) % step["list"] == 0:
                before = self.keys(int.from_bytes(raw, "big"), rest, root)
                if before is not None:
                    return (*before, (at-start)//step["list"])
        return None

    def slot(self, p, keys):
        """The word of a field, the other way round."""
        at, keys = p["root"], list(keys)
        for step in p["steps"]:
            if "field" in step:
                at += step["field"]
            elif "row" in step:
                at += step["row"]*keys.pop(0)
            else:
                raw = b"".join(map(interp.encode, {"key-slot": (keys[0], at), "slot-key": (at, keys[0])}[step["map"]] if "map" in step else (at,)))
                self.learn([raw])
                at = digest(raw)+(0 if "hash" in step else step.get("list", 0)*keys.pop(0))
        return at+p["offset"]

    def words_for(self, state):
        """The storage that has these fields and nothing else."""
        words = defaultdict(int)
        for p in self.places:
            for (field, keys), v in state.items():
                if field == p["field"] and "steps" in p:
                    words[self.slot(p, keys)] |= v << p["shift"]
        return dict(words)

    def locate(self, slot):
        """The fields in this word, with their keys."""
        if slot not in self.known:
            found = [(p, keys) for p in self.places if "steps" in p and (keys := self.keys(slot-p["offset"], p["steps"], p["root"])) is not None]
            if not found:
                return []
            self.known[slot] = found
        return self.known[slot]

    def read(self, kinds, words=None):
        """The state of the draft, and the used slots that no field explains."""
        words = self.words if words is None else words
        state, lost = {(f, ()): v for f, v in self.fixed.items() if v}, []
        tails = set()
        for slot, word in words.items():
            for p, keys in self.locate(slot) if word else ():
                if isinstance(kinds.get(p["field"]), list) and kinds[p["field"]][0] == "text":
                    text, used = self.text(slot, words)
                    tails |= used
                    v = int.from_bytes(text, "big")+sum(256**k for k in range(len(text)))
                else:
                    v = word >> p["shift"] & (1 << p["bits"])-1
                if v:
                    state[p["field"], keys] = v
        for slot, word in words.items():
            if word and slot not in tails and not self.locate(slot) and not self.rest(kinds, slot):
                lost.append(slot)
        return state, lost

    def rest(self, kinds, slot):
        """Whether a text of Vyper can reach this slot. A shorter text leaves the end of a longer one there, and nobody reads it."""
        texts = {f: (k[1]+31)//32 for f, k in kinds.items() if isinstance(k, list) and k[0] == "text"} if self.flavour == "Vyper" else {}
        return any(i <= texts.get(p["field"], 0) for i in range(1, min(max(texts.values(), default=0), 128)+1) for p, _ in self.locate(slot-i))

    def text(self, slot, words):
        word = words[slot]
        if self.flavour == "Vyper":
            size, start = word, slot+1
        elif word & 1:
            size, start = word >> 1, int.from_bytes(keccak(interp.encode(slot)), "big")
        else:
            return word.to_bytes(32, "big")[:(word & 255) >> 1], set()
        size = min(size, 4096)
        used = range(start, start+(size+31)//32)
        return b"".join(interp.encode(words.get(s, 0)) for s in used)[:size], set(used)


# The bytes on Anvil

SHORT, BITS = "calldata that is too short", "bits above an address or a small number"
REFUSED = "no such method or reentry"        # what the interpreter of the draft says
INVALID = "INVALID"     # instead of the data of a call that ends with this instruction


class Seen:
    """What one call did. `diff` has the old and the new values of every account."""
    def __init__(self, ok, data, logs, diff, trace, calls):
        self.ok, self.logs, self.diff, self.trace, self.calls = ok, logs, diff, trace, calls
        self.data = INVALID if not ok and trace["o"] == 0xfe else data


class Request:
    """A call that the contract made, and the answer."""
    def __init__(self, frame):
        self.kind, self.to, self.data = frame["type"], int(frame.get("to", "0x0"), 16), bytes.fromhex(frame["input"][2:])
        self.value, self.ok = int(frame.get("value") or "0x0", 16), "error" not in frame
        self.answer = bytes.fromhex((frame.get("output") or "0x")[2:])
        self.calls = [Request(x) for x in frame.get("calls", [])]


def logs_of(frame):
    """The events in their order, without those of calls that failed."""
    if frame.get("error"):
        return []
    return [(int(x.get("index", "0x0"), 16), x) for x in frame.get("logs", [])]+[x for c in frame.get("calls", []) for x in logs_of(c)]


def shown_log(x):
    return int(x["address"], 16), tuple(int(t, 16) for t in x["topics"]), bytes.fromhex(x["data"][2:])


class Bytes:
    """A call is only traced, which changes nothing. `keep` books what it did."""

    def __init__(self, node, build, runtime, creation, places):
        self.node, self.build, self.creation, self.places = node, build, creation, places
        self.at, self.store, self.balance = None, None, 0
        node.rpc("anvil_autoImpersonateAccount", True)
        self.rich = set(PEOPLE)
        node.many([("anvil_setBalance", chain.address(p), hex(10**24)) for p in PEOPLE]+[("anvil_setCode", chain.address(p), "0x"+RESPONDER.hex()) for p in OTHERS])
        self.told, self.asked, self.born = {}, set(), (1, node.now)
        # The hashes of a fixed key that an optimiser has computed, so that no trace shows them.
        self.computed = [b"".join(map(interp.encode, families.KNOWN[h][1:])) for code in (runtime, creation) for h in families.study(code, build)]

    def height(self):
        """The number of the block. One comes every 12 seconds after the creation."""
        number, time = self.born
        return number - (time-self.node.now)//12

    def world(self):
        """What the specification sees of the chain."""
        w = simulate.World(self.node.now)
        w.block, w.chain = self.height(), 31337
        return w

    def tell(self, answers):
        """What the other contracts will answer."""
        new = {k: answers.get(k, 0) for k in {*self.told, *answers} if self.told.get(k, 0) != answers.get(k, 0)}
        if new:
            self.node.many([("anvil_setStorageAt", chain.address(who), f"0x{slot:064x}", f"0x{v:064x}") for (who, slot), v in new.items()])
            self.told = dict(answers)

    def request(self, sender, to, data, value):
        if sender not in self.rich:
            self.rich.add(sender)
            self.node.rpc("anvil_setBalance", chain.address(sender), hex(10**24))
        return {"from": chain.address(sender), "data": "0x"+data.hex(), "value": hex(value), "gas": hex(12_000_000), "gasPrice": "0x0",
                **({"to": chain.address(to)} if to else {})}

    def mined(self, sender, to, data, value):
        """A real transaction."""
        self.node.rpc("evm_setNextBlockTimestamp", hex(self.node.now))
        return self.node.receipt(self.node.rpc("eth_sendTransaction", self.request(sender, to, data, value)))

    def trace(self, sender, to, data, value, me):
        tx, time = self.request(sender, to, data, value), {"blockOverrides": {"time": hex(self.node.now), "number": hex(self.height())}}
        ways = ({"tracer": "callTracer", "tracerConfig": {"withLog": True}},
                {"tracer": "prestateTracer", "tracerConfig": {"diffMode": True}},
                {"tracer": TRACER.replace("\n", "") % chain.address(me)})
        frame, diff, trace = self.node.many([("debug_traceCall", tx, "latest", way | time) for way in ways])
        ok = "error" not in frame
        return Seen(ok, bytes.fromhex(frame.get("output", "0x")[2:]), [shown_log(x) for _, x in sorted(logs_of(frame), key=lambda x: x[0])],
                    diff if ok else {"pre": {}, "post": {}}, trace, [Request(x) for x in frame.get("calls", [])])

    def after(self, seen):
        """The storage and the ether of the contract after this call."""
        me = chain.address(self.at)
        self.store.learn([bytes.fromhex(x.removeprefix("0x")) for x in seen.trace["h"]])
        old, new = ({int(s, 16): int(v, 16) for s, v in seen.diff[k].get(me, {}).get("storage", {}).items()} for k in ("pre", "post"))
        ether = seen.diff["post"].get(me, {}).get("balance")
        return self.store.words | dict.fromkeys(old, 0) | new, self.balance if ether is None else int(ether, 16)

    def keep(self, seen):
        self.store.words, self.balance = self.after(seen)
        orders = []
        for who, new in seen.diff["post"].items():
            old = seen.diff["pre"].get(who, {}).get("storage", {})
            orders += [("anvil_setStorageAt", who, s, f"0x{int(new.get('storage', {}).get(s, '0x0'), 16):064x}") for s in {*old, *new.get("storage", {})}]
            orders += [("anvil_setCode", who, new["code"])] if "code" in new else []
            if int(who, 16) not in self.rich:
                orders += [("anvil_setBalance", who, new["balance"])] if "balance" in new else []
                orders += [("anvil_setNonce", who, hex(new["nonce"]))] if "nonce" in new else []
        if orders:
            self.node.many(orders)

    def back(self, words, balance):
        """Return to an earlier state of the contract."""
        me, now = chain.address(self.at), self.store.words
        orders = [("anvil_setStorageAt", me, f"0x{s:064x}", f"0x{words.get(s, 0):064x}") for s in {*now, *words} if now.get(s, 0) != words.get(s, 0)]
        self.node.many([*orders, ("anvil_setBalance", me, hex(balance))])
        self.store.words, self.balance = dict(words), balance

    def deploy(self, sender, args, value=0):
        """Mined, because the contract needs its code. The trace before it tells the hashes and the answer."""
        self.node.now += 1
        self.born = int(self.node.rpc("eth_blockNumber"), 16)+1, self.node.now
        self.store = Store(self.places, self.build.get("language"))
        self.store.learn(self.computed)
        data = self.creation+args
        me = interp.create_address(sender, int(self.node.rpc("eth_getTransactionCount", chain.address(sender), "latest"), 16))
        seen = self.trace(sender, None, data, value, me)
        if seen.ok:
            r = self.mined(sender, None, data, value)
            assert int(r["status"], 16) == 1 and int(r["contractAddress"], 16) == me, "the trace and the transaction differ"
            self.at, self.balance = me, 0
            self.store.words, self.balance = self.after(seen)
            installed = bytes.fromhex(self.node.rpc("eth_getCode", chain.address(me), "latest")[2:])
            for p in self.places:
                if "code" in p:
                    self.store.fixed[p["field"]] = int.from_bytes(installed[p["code"]:p["code"]+p["bytes"]], "big")
        return seen

    def call(self, sender, data, value):
        return self.trace(sender, self.at, data, value, self.at)

    def confirmed(self, sender, data, value, seen):
        """Whether a mined transaction does the same. Too many blocks after the creation nobody asks."""
        blocks = self.height()-1-int(self.node.rpc("eth_blockNumber"), 16)
        if blocks > 5000:
            return True
        snapshot = self.node.rpc("evm_snapshot")
        if blocks > 0:
            self.node.rpc("anvil_mine", hex(blocks), "0x0")
        r = self.mined(sender, self.at, data, value)
        self.node.revert(snapshot)
        return (int(r["status"], 16) == 1) == seen.ok and [shown_log(x) for x in r["logs"]] == seen.logs


# The draft

def export(name, text):
    """The specification of the draft, or what its reader says."""
    with TemporaryDirectory(prefix="hence-import-") as tmp:
        file = Path(tmp)/f"{name}.hence"
        file.write_text(text)
        run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", str(file)], cwd=simulate.ROOT, capture_output=True, text=True)
    if run.returncode or not run.stdout:
        return None, run.stderr.strip().replace(f"{file}: ", "") or "the reader gave no answer"
    return json.loads(run.stdout), None


METHOD = r"\s*(external|constructor|receive)\b"
FIELD = r"\s*(state|entity|relation|endpoint|enum|const|event|error|invariant)\b"


def blocks(lines, head=METHOD):
    """The methods of a source as (first line, line after the last), or its declarations."""
    start = None
    for i, x in enumerate(lines):
        if start is None and re.match(head, x):
            start, depth, opened = i, 0, False
        if start is not None:
            plain = re.sub(r'"[^"]*"|//.*', "", x)
            depth += plain.count("{")-plain.count("}")
            opened = opened or "{" in plain or head is FIELD
            if opened and depth <= 0:
                yield start, i+1
                start = None


def without(line, name):
    """A line whose call does not let the method NAME in."""
    return re.sub(r"\bduring \(([^()]*)\)", lambda m: f"during ({', '.join(x for x in re.split(r'[\s,]+', m[1]) if x and x != name)})", line)


def waiting(source, methods, unfinished, brief=False):
    """Those of METHODS that let others in, if one of the others is not finished yet. A proof of them needs all of these."""
    out, source = {}, source.split("\n")
    texts = {m["signature"]: source[a:b] for a, b in blocks(source) for m in methods if a < m["line"] <= b}
    unfinished = {re.split(r"\(", n)[0].split()[-1] for n in unfinished if n[0] != "("}
    while True:
        new = {n: names for n, text in texts.items() if n not in out and (names := sorted(x for x in unfinished if any(without(y, x) != y for y in text)))}
        if not new:
            groups = defaultdict(list)
            for n, names in out.items():
                groups[", ".join(names[:3])+f" and {len(names)-3} others"*(len(names) > 3)].append(n)
            return {", ".join(some): f"it waits for {names}, which can be called meanwhile" for names, some in groups.items()} if brief else out
        out |= new
        unfinished |= {n.split("(")[0] for n in new}


def described(name, text):
    """The specification of the methods that are described and that the reader accepts, what is wrong with the others,
    whether the constructor is described, and the text that is left."""
    lines, wrong = text.split("\n"), {}
    title = lambda a: re.sub(r"\s*\{.*", "", lines[a].strip())
    called = dict(re.findall(r"^\s+(\w+) as (\w+)\(", text, re.M))        # the name in the draft -> the name in the ABI
    for a, b in blocks(lines):
        if any(re.search(r"//\s*TODO", x) for x in lines[a:b]):
            wrong[a] = title(a), next(y for x in lines[a:b] if (y := re.sub(r"^//\s*", "", x.strip())) and re.search(r"(^|//\s*)TODO", y))
            lines[a:b] = [""]*(b-a)
    while True:
        spec, said = export(name, "\n".join(lines))
        gone = re.search(r"no external method (\w+) that could stay open", said or "")
        if gone and any(re.search(rf"\b{gone[1]}\(", m) for m, _ in wrong.values()):
            # Others name the method that is still open. The comparison goes on without a call to it.
            left = [without(x, gone[1]) for x in lines]
            if left != lines:
                lines = left
                continue
        gone = re.search(r"there is no (\w+) with", said or "")
        if gone and any(re.search(rf"\b{gone[1]}\(", m) for m, _ in wrong.values()):
            # The section `abi` gives a method that is still open the name that the language keeps for itself.
            left = ["" if re.match(rf"\s+{gone[1]} as \w+\(", x) else x for x in lines]
            if left != lines:
                lines = left
                continue
        at = re.match(r"line (\d+)", said or "")
        # A declaration that the reader refuses costs the methods that use it.
        block = at and next(((a, b) for head in (METHOD, FIELD) for a, b in blocks(lines, head) if a < int(at[1]) <= b), None)
        if not block:
            return spec, said, [{"line": a+1, "method": re.sub(r"\w+(?=\()", lambda x: called.get(x[0], x[0]), m, count=1), "why": w}
                                for a, (m, w) in sorted(wrong.items())], \
                not any(m.startswith("constructor") for m, _ in wrong.values()), lines
        wrong[block[0]] = title(block[0]), said
        lines[block[0]:block[1]] = [""]*(block[1]-block[0])


def literals(x):
    """The numbers in the tests of a draft and their neighbours. A wrong one is only noticed close to it."""
    if isinstance(x, dict):
        return {n for k, v in x.items() if k != "line" for n in literals(v)}
    if isinstance(x, list):
        return {n for v in x for n in literals(v)}
    return {n for n in (x-1, x, x+1) if 2 < n < 2**256} if isinstance(x, int) and not isinstance(x, bool) else set()


def refusal(spec, why):
    return INVALID if why and why[0] == "invalid" else simulate.refusal(spec, why)


class Unjudged(Exception):
    """The comparison cannot say what the draft does."""


class Another(Exception):
    """The draft makes another call than the bytes."""
    def __init__(self, wanted, real):
        self.wanted, self.real, self.inner = wanted, real, None     # the method that has entered during a call and makes it


class Entered(Exception):
    """Somebody entered during a call, and the draft and the bytes do not agree whether that is allowed."""
    def __init__(self, during, name, real):
        self.during, self.name, self.real = during, name, real


class Inside(Exception):
    """A method that may enter during a call succeeds on one side only."""
    def __init__(self, during, name, why):
        self.during, self.name, self.said, self.real = during, name, f"{name} reverts: {why}", f"{name} succeeds"


class Early(Exception):
    """A method that enters during a call answers something else: a change stands on the other side of the call."""
    def __init__(self, during, method, said, real):
        self.during, self.method, self.said, self.real = during, method, said, real


class Traced(simulate.Run):
    """Also notes which statements had an effect, so that a comparison without them does not count for them."""
    tried, requests, opened = None, [], False

    def body(self, steps, env, path=()):
        env = list(env)
        for s in steps:
            try:
                done, values, env = super().body([s], env, path)
            except simulate.Revert:
                if s["op"] == "require" and self.at is s:
                    self.tried.add((s.get("line"), "refuses"))
                raise
            if s["op"] == "require":
                self.tried.add((s.get("line"), "passes"))
            elif s["op"] in ("emit", "send", "call", "create"):
                self.tried.add((s.get("line"), "runs"))
            if done:
                return done, values, env
        return False, [], env

    def outside(self, s, ev):
        """The next call of the bytes gives the answer, if it is the same call."""
        value, target, args = ev(s["value"]), ev(s["target"]), list(map(ev, s.get("args", [])))
        named = s["op"] == "call"
        if s["op"] == "create":
            raise Unjudged("a new contract")
        if named and not simulate.accepts(s["method"]["inputs"], args) or value >= 2**256:
            raise simulate.Revert("argument too large")
        why = self.why(s.get("why"), ev)
        if s.get("during"):
            self.commit(False)
            self.updates, self.wrote = [], []
        self.tell()
        data = selector(s["method"]["signature"]).to_bytes(4, "big")+words_of(s["method"]["inputs"], args) if named else b""
        real = self.requests.pop(0) if self.requests else None
        if real is None and named and target not in OTHERS and target != self.ctx["self"]:
            raise simulate.Revert("no code at the target", why)      # solc looks before it calls
        if real is None or (real.to, real.data, real.value) != (target, data, value):
            raise Another((target, data, value), real)
        named_ = f"{s['method']['name']}" if named else "send"
        before, me = self.c.running, self.ctx["self"]
        # A view changes nothing, so it closes nothing. The same holds for a static call as long as no other call has let anybody in:
        # what the draft has changed so far waits for the end, and only views can enter, with the state from before.
        opened, self.opened = self.opened, self.opened or bool(s.get("during"))
        if not self.view and (s.get("during") or opened or real.kind != "STATICCALL"):
            self.c.running = (dict(self.c.state), s["during"]) if s.get("during") else None
        try:
            for x in [real] if target == me else [x for x in real.calls if x.to == me]:
                self.entry(named_, me if target == me else target, x, real.kind == "STATICCALL")
        finally:
            self.c.running = before
        if s.get("during"):
            self.state = dict(self.c.state)
        if not real.ok:
            raise simulate.Revert("the other contract refuses", ["passed", real.answer.hex()] if why and why[0] == "passed" else why)
        if not named:
            return []
        outs = s["method"]["outputs"]
        if target not in (*OTHERS, me) or len(real.answer) < 32*len(outs):
            raise simulate.Revert("malformed answer", why)
        out = interp.words(real.answer)[:len(outs)]
        if not simulate.accepts(outs, out):
            raise simulate.Revert("malformed answer", why)
        return out

    def entry(self, during, sender, x, static):
        """A call into the contract while it waits."""
        spec, rest = self.c.spec, Traced.requests
        m = next((m for m in spec["methods"] if len(x.data) >= 4 and selector(m["signature"]) == int.from_bytes(x.data[:4], "big")), None)
        name = m["name"] if m else "receive" if not x.data or spec.get("any") else None
        args = m and len(x.data) >= 4+32*len(m["inputs"]) and interp.words(x.data[4:])[:len(m["inputs"])]
        if static and not (m and m["view"]):
            return      # Whatever it wants to change fails there anyway.
        if name is None or m and args is False or m and any(s["abi"] == "string" for s in m["inputs"]):
            if x.ok:
                raise Unjudged("a method that the draft does not have")
            return
        Traced.requests, ok = [y for y in x.calls if not 0 < y.to < 0x20], True
        kept, logs = dict(self.c.state), len(self.w.logs)
        try:
            result = self.w.message(sender, self.ctx["self"], m["signature"] if m else "receive", args or [], x.value)
        except Another as e:
            e.inner = e.inner or name
            raise
        except simulate.Revert as e:
            if x.ok and str(e) == "malformed answer":       # this is found where nobody enters
                raise Unjudged("the code takes an answer that does not fit its type") from e
            if x.ok and str(e) != REFUSED:
                raise Inside(during, name, e) from e
            ok, self.c.state = False, kept
            del self.w.logs[logs:]
        finally:
            Traced.requests = rest
        if ok != x.ok:
            raise Entered(during, name, x.ok)
        if ok and m and (said := words_of(m["outputs"], result if isinstance(result, tuple) else (result,) if m["outputs"] else ())) != x.answer:
            raise Early(during, m, said, x.answer)

    def commit(self, first):
        super().commit(first)
        for (table, keys, how, x), (s, line, _, _) in zip(self.updates, self.wrote):
            if how == "solve" or (x != self.state.get((table, keys), 0) if how == "set" else x):
                self.tried.add((line, "changes"))


simulate.Run = Traced


def statements(steps):
    """The lines of a body and what has to happen there at least once."""
    for s in steps:
        if s["op"] == "require":
            yield from ((s.get("line"), x) for x in ("refuses", "passes"))
        elif s["op"] in ("emit", "send", "call", "create"):
            yield s.get("line"), "runs"
        elif s["op"] == "write":
            yield s.get("line"), "changes"
        elif s["op"] == "branch":
            yield from statements(s["yes"])
            yield from statements(s["no"])


def effects(spec):
    """Statements of all entry points, including nested branches."""
    def walk(steps):
        for s in steps:
            yield s
            for k in ("yes", "no", "body"):
                yield from walk(s.get(k, []))
    for m in [*spec["methods"], spec["constructor"], spec["receive"]]:
        if m:
            yield from walk(m["body"])


def asked(spec):
    """The methods of other contracts that the draft calls."""
    return [s["method"] for s in effects(spec) if s["op"] == "call"]


class Names:
    """Values as a reader of the draft would write them."""

    def __init__(self, build, spec, me):
        self.people, self.spec = {**PEOPLE, **OTHERS, 0: "zero", me: "this"}, spec
        self.calls = {selector(m["signature"]): m for m in asked(spec)} if spec else {}
        self.errors = {selector(self.signature(e)): e for e in build["abi"] if e["type"] == "error"}
        self.events = {topic(self.signature(e)): e for e in build["abi"] if e["type"] == "event"}
        self.kinds = {t["name"]: t["value"] for t in spec["tables"]} if spec else {}
        self.keys = {t["name"]: t["keys"] for t in spec["tables"]} if spec else {}

    @staticmethod
    def signature(e):
        def one(x):
            return "("+",".join(map(one, x["components"]))+")"+x["type"][5:] if x["type"].startswith("tuple") else x["type"]
        return f"{e.get('name', 'constructor')}({','.join(map(one, e['inputs']))})"

    def value(self, kind, v):
        if kind == "address":
            return self.people.get(v, hex(v))
        if kind == "bool" and v < 2:
            return bool(v)
        if isinstance(kind, list) and kind[0] == "text" or kind == "string":
            return (v if isinstance(v, bytes) else spelled(v)).decode("latin1")
        if isinstance(v, bytes):
            return "0x"+v.hex()
        if isinstance(v, (list, tuple)):
            return [self.value(None, x) for x in v]
        return v if v < 2**64 else "2^256-1" if v == MAX else hex(v) if kind == "bytes32" else str(v)

    def field(self, table, keys):
        shown = ", ".join(str(self.value(k, x)) for k, x in zip(self.keys.get(table, [None]*len(keys)), keys))
        record, dot, field = table.partition(".")
        return table if not keys else f"{record}({shown}){dot}{field}"

    def flat(self, types, data):
        """Values without dynamic parts, otherwise the bytes."""
        if any(dynamic(t) or parts(t) or t["type"] == "tuple" for t in types) or len(data) != 32*len(types):
            return "0x"+data.hex()
        return [self.value(t["type"], v) for t, v in zip(types, interp.words(data))]

    def request(self, to, data, value):
        m = self.calls.get(int.from_bytes(data[:4], "big")) if data else None
        said = f"{m['name']}({', '.join(str(self.value(s['type'], v)) for s, v in zip(m['inputs'], interp.words(data[4:])))})" if m else "0x"+data.hex() if data else "no data"
        return f"{self.people.get(to, hex(to))}: {said}"+(f" value {value}" if value else "")

    def reason(self, data):
        if data == INVALID:
            return "INVALID, all gas is gone"
        if not data:
            return "no data"
        head = int.from_bytes(data[:4], "big")
        if head == 0x08C379A0 and len(data) >= 68:
            size = int.from_bytes(data[36:68], "big")
            return json.dumps(data[68:68+size].decode("latin1"))
        if head == 0x4E487B71:
            code = int.from_bytes(data[4:], "big")
            return f"Panic({code:#x})"+{0x11: " overflow", 0x12: " division by zero", 1: " assert", 0x32: " index", 0x21: " enum"}.get(code, "")
        if e := self.errors.get(head):
            shown = self.flat(e["inputs"], data[4:])
            return f"{e['name']}({', '.join(map(str, shown)) if isinstance(shown, list) else shown})"
        return "0x"+data.hex()

    def log(self, x):
        _, topics, data = x
        e = topics and self.events.get(topics[0])
        if not e:
            return "event "+", ".join([hex(t) for t in topics]+["0x"+data.hex()])
        plain = self.flat([i for i in e["inputs"] if not i["indexed"]], data)
        if not isinstance(plain, list):
            return f"{e['name']}({plain})"
        marked, plain = iter(topics[1:]), iter(plain)
        return f"{e['name']}({', '.join(str(self.value(i['type'], next(marked)) if i['indexed'] else next(plain)) for i in e['inputs'])})"


# The comparison

class Call:
    def __init__(self, entry, args, sender, value, after, dirty=None, answers=None):
        self.entry, self.args, self.sender, self.value, self.after, self.dirty, self.answers = entry, args, sender, value, after, dirty, answers or {}

    def but(self, **other):
        return Call(**{**self.__dict__, **other})

    def sloppy(self):
        """What a strict reader of the calldata would refuse."""
        if self.dirty == -1:
            return SHORT
        if self.dirty is not None or any(isinstance(v, int) and v >= limit(t["type"]) for v, t in zip(self.args, self.entry["inputs"])):
            return BITS

    def data(self):
        if self.entry["type"] != "function":
            return self.entry["data"]
        return selector(self.entry["signature"]).to_bytes(4, "big")+soiled(encode(self.entry["inputs"], self.args), self.dirty)


class Comparison:
    def __init__(self, bytes_, spec, made, seed):
        self.b, self.spec, self.made, self.build, self.rng = bytes_, spec, made, bytes_.build, random.Random(seed)
        self.kinds = {t["name"]: t["value"] for t in spec["tables"]}
        self.methods = {m["signature"]: m for m in spec["methods"]}
        self.entries = [e | {"signature": Names.signature(e)} for e in self.build["abi"] if e["type"] == "function"]
        self.entries += [{"type": "raw", "signature": s, "inputs": [], "data": d, "stateMutability": "payable"}
                         for s, d in (("(no calldata)", b""), ("(unknown method)", b"\xde\xad\xbe\xef"+bytes(64)))]
        self.done, self.edges, self.corpus, self.next = defaultdict(Counter), set(), [], []
        self.stated = sorted(literals([m["body"] for m in spec["methods"]]))
        # Long numbers of the draft, such as the hash of the name of a role. Nobody guesses them.
        self.names = [n for n in self.stated if n > 2**64 and {n-1, n+1} <= {*self.stated}]
        self.numbers, self.found, self.lost, self.samples = [], {}, {}, defaultdict(list)
        self.good, self.visits, self.locked = {}, Counter(), defaultdict(set)
        self.odd, self.saved, self.quiet, self.loose, self.why = False, [], 0, defaultdict(set), defaultdict(Counter)
        self.far = {}       # for each method the longest way of a call that failed, while none has succeeded
        # The calls that led to the present state, for each method the shortest way to a success, and for each end of a path a call.
        self.origin, self.path, self.ways, self.ends = None, [], {}, {}
        self.states, self.calls_out, self.entered = [], False, defaultdict(set)
        self.theme, self.tried, self.passed, self.creating = [], set(), defaultdict(set), False
        self.wanted = {n: set(statements(m["body"])) for n, m in self.methods.items()}

    def judged(self, call):
        """Run a call on both sides. Gives what the bytes did, and the first difference."""
        b, m = self.b, self.methods.get(call.entry["signature"])
        before, _ = b.store.read(self.kinds)
        names, data = Names(self.build, self.spec, b.at), call.data()
        world, Traced.tried = b.world(), self.tried
        contract = world.at[b.at] = simulate.Contract(self.spec)
        contract.state = dict(before)
        world.ether = {b.at: b.balance, call.sender: 10**24}
        b.tell(call.answers)
        seen = b.call(call.sender, data, call.value)
        # The precompiled contracts are a part of a computation.
        Traced.requests = [x for x in seen.calls if not 0 < x.to < 0x20]
        after, lost = b.store.read(self.kinds, b.after(seen)[0])
        for slot in lost:
            self.lost.setdefault(slot, call.entry["signature"])
        if call.entry["type"] == "function" and m is None:
            return seen, before, after, None
        differ = lambda kind, draft, real, **more: (seen, before, after, {"kind": kind, **more, "draft": draft, "bytes": real})
        try:
            args = accepted(self.spec, call.entry["inputs"], call.data()[4:]) if call.sloppy() else call.args
            if args is None:
                raise simulate.Revert("bad call")
            args = told(args)
            result = world.call(call.sender, b.at, "receive" if call.entry["signature"] == "(no calldata)" else call.entry["signature"], *args, value=call.value)
        except simulate.Stuck as e:
            return differ("invariant", str(e), "succeeds" if seen.ok else "reverts")
        except Unjudged:
            return seen, before, after, None
        except Entered as e:
            self.entered[call.entry["signature"], e.during, e.real].add(e.name)
            return seen, before, after, None
        except Inside as e:
            return differ("inside", e.said, e.real, field=f"a call back during {e.during}", inner=e.name)
        except Early as e:
            show = lambda x: f"{e.method['name']} answers {names.flat([{'type': o['abi']} for o in e.method['outputs']], x)}"
            return differ("order", show(e.said), show(e.real), field=f"changes before the call of {e.during}", was="-")
        except Another as e:
            return differ("call", names.request(*e.wanted), names.request(e.real.to, e.real.data, e.real.value) if e.real else "no call", **({"inner": e.inner} if e.inner else {}))
        except simulate.Revert as e:
            want = refusal(self.spec, e.why)
            if not seen.ok and want == seen.data:
                return seen, before, after, None
            if sloppy := str(e) == "bad call" and call.sloppy() or ("answers of other contracts that do not fit their types" if str(e) == "malformed answer" else None):
                self.loose[sloppy].add(call.entry["signature"])
                return seen, before, after, None
            if seen.ok:
                return differ("status", f"reverts: {e}", "succeeds")
            passed = seen.data and any(not x.ok and x.answer == seen.data for x in seen.calls)
            return differ("reason", names.reason(want), names.reason(seen.data), why=str(e), **({"try": "call ... else its reason"} if passed else {}))
        if not seen.ok:
            return differ("status", "succeeds", f"reverts: {names.reason(seen.data)}")
        want = words_of(m["outputs"], result if isinstance(result, tuple) else (result,) if m["outputs"] else ()) if m else b""
        if want != seen.data:
            outs = call.entry.get("outputs", [])
            return differ("answer", names.flat(outs, want), names.flat(outs, seen.data))
        if Traced.requests:
            x = Traced.requests[0]
            return differ("call", "no call", names.request(x.to, x.data, x.value))
        new = {k: v for k, v in contract.state.items() if v}
        for k in sorted(set(new) | set(after), key=str):
            if new.get(k, 0) != after.get(k, 0):
                shown = [names.value(self.kinds.get(k[0]), s.get(k, 0)) for s in (before, new, after)]
                return differ("state", shown[1], shown[2], field=names.field(*k), was=shown[0])
        logs = [self.log(b.at, x[1:]) for x in world.logs]
        if logs != [x for x in seen.logs if x[0] == b.at]:
            i = next((i for i, (x, y) in enumerate(zip(logs, seen.logs)) if x != y), min(len(logs), len(seen.logs)))
            show = lambda xs: names.log(xs[i]) if i < len(xs) else "no event"
            return differ("event", show(logs), show(seen.logs), number=i+1)
        return seen, before, after, None

    def log(self, at, item):
        name, *xs = item
        e = next(e for e in self.spec["events"] if e["name"] == name)
        flags = [s["indexed"] for s in e["inputs"] for _ in range(s.get("count", 1))]
        return (at, (topic(e["signature"]), *(x for x, i in zip(xs, flags) if i)),
                words_of([s for s in e["inputs"] if not s["indexed"]], [x for x, i in zip(xs, flags) if not i]))

    # Choosing calls

    def number(self, top):
        r = self.rng
        k = r.random()
        if k < .3 and self.theme:
            x = r.choice(self.theme)
            x = max(0, r.choice([x, x, x//2, x-1, x+1, 1]))
        elif k < .5 and (known := self.stated if self.stated and r.random() < .3 else self.numbers):
            x = r.choice(known)
            x = max(0, r.choice([x, x, x+1, x-1, x//2, 2*x]))
        elif k < .85:
            x = r.randrange(r.choice([2, 5, 100, 10**4, 10**9, 10**19]))
        else:
            x = r.choice([0, 1, top-1, top//2, r.randrange(top)])
        # A few are too large for a small type. Above 2^256 there is no such calldata.
        return x if x < top or x < 2**256 and r.random() < .02 else x % top

    def answers(self):
        """The next answers of the other contracts, for the methods that somebody has asked."""
        r, out = self.rng, {}
        for who, head in sorted(self.b.asked):
            out[who, head | HOW] = r.choice([0]*20+[1, 2, 3, 3, 3, 4])
            if out[who, head | HOW] == 3:
                e = r.choice([e for e in self.entries if not any(map(dynamic, e["inputs"])) and len(e["inputs"]) < 4])
                out |= self.entering(who, Call(e, [self.value(t) for t in e["inputs"]], 0, 0, 0))
            for i in range(4):
                out[who, head | i << 32] = min(MAX, r.choice([1, 1, self.number(MAX+1), r.randrange(10**6), 0, r.choice([*OTHERS])]))
        return out

    @staticmethod
    def entering(who, call):
        """What this contract has to know to make the call when it is asked."""
        data = call.data()[:128]
        return {(who, SIZE): len(data)} | {(who, BACK+i): int.from_bytes(data[32*i:32*i+32].ljust(32, b"\0"), "big") for i in range(4)}

    def visit(self, call, seen, start):
        """Let every other contract that this call asks fail in each way, and then call back once with each method. The last call of
        that method that succeeded is a good try."""
        name = call.entry["signature"]

        def attempt(who, head, how, more=()):
            def run(c):
                self.b.node.now = start+c.after
                return self.judged(c)
            trial = call.but(answers=call.answers | {(who, head | HOW): how} | dict(more))
            inside, old, _, wrong = run(trial)
            self.note(trial, inside, old, wrong, run)
            return inside
        for x in seen.calls:
            key = name, x.to, x.data[:4]
            if x.to not in OTHERS or self.visits[key] == 3:
                continue
            self.visits[key] += 1
            head = int.from_bytes(x.data[:4], "big")
            for how in (1, 2, 4):
                self.edges |= {tuple(j) for j in attempt(x.to, head, how).trace["j"]}
            for e in self.entries:
                back = self.good.get(e["signature"]) or Call(e, [self.value(t) for t in e["inputs"]], 0, 0, 0)
                if len(back.data()) > 128 or e["signature"] == "(unknown method)":
                    continue
                inside = attempt(x.to, head, 3, self.entering(x.to, back))
                entry = next((z for y in inside.calls for z in y.calls if z.to == self.b.at and z.data == back.data()), None)
                if entry and not entry.ok and self.b.call(x.to, back.data(), 0).ok:
                    self.locked[name, x.data[:4]].add(e.get("name", "receive"))

    def person(self):
        known = [x for x in self.theme if x in PEOPLE or x in OTHERS or x == self.b.at]
        if known and self.rng.random() < (.9 if self.creating else .6):
            return self.rng.choice(known)
        return self.rng.choice([*PEOPLE, *PEOPLE, *PEOPLE, 0, self.b.at or 0, *OTHERS, *(OTHERS if self.calls_out else ())])

    def sender(self):
        x = self.person()
        return x if x in PEOPLE else self.rng.choice([*PEOPLE])

    def value(self, t):
        r = self.rng
        if p := parts(t):
            return [self.value(p[0]) for _ in range(p[1] if p[1] is not None else r.randrange(4))]
        if t["type"] == "tuple":
            return [self.value(c) for c in t["components"]]
        if t["type"] in ("string", "bytes"):
            return r.choice([b"", b"abc", b"x"*31, b"y"*32, b"z"*40])
        if t["type"] == "address":
            return self.person()
        if t["type"] == "bool":
            return r.randrange(2)
        if re.fullmatch(r"bytes\d+", t["type"]):
            n = int(t["type"][5:])
            if (names := [x for x in self.names if not x % 2**(256-8*n)]) and r.random() < .4:
                return r.choice(names)
            return self.number(2**(8*n)) << 256-8*n
        if t["type"].startswith("int"):
            top = 2**(int(t["type"][3:] or 256)-1)
            return self.number(top)*r.choice([1, 1, -1])
        return self.number(limit(t["type"]))

    def fresh(self):
        r = self.rng
        # The keys and the value of one stored field, or of two, are likely to belong together.
        state, _ = self.b.store.read(self.kinds)
        self.theme = [x for (_, keys), v in r.sample(sorted(state.items(), key=str), min(len(state), r.choice([1, 1, 2]))) for x in (*keys, v)]
        # Methods with few successful calls come first, and those with a statement that nothing has reached.
        half = self.half()
        weights = [(0.2 if e["type"] == "raw" else 0.4 if e.get("stateMutability") in ("view", "pure") else 1)
                   * (4 if self.wanted.get(e["signature"], set())-self.tried else 2 if self.passed[e["signature"]] & half else 1)/(1+self.done[e["signature"]]["ok"])**.5 for e in self.entries]
        e = r.choices(self.entries, weights)[0]
        pays = e.get("stateMutability") == "payable" or e.get("payable")
        value = r.choice([0, 1, 10**9, 10**18]) if pays else r.choice([0]*30+[1])
        # Calldata that is too short, or an address or a small number with other bits above it.
        dirty = [-1]+[i for i, t in enumerate(e["inputs"]) if limit(t["type"]) < 2**256] if e["inputs"] and not any(dynamic(t) for t in e["inputs"]) else []
        return Call(e, [self.value(t) for t in e["inputs"]], self.sender(), value, r.choice([1, 1, 1, 60, 3600, 86400, 40*86400]),
                    r.choice(dirty) if dirty and r.random() < .03 else None, self.answers())

    def decodes(self):
        """The line with which the draft reads calldata as the bytes do."""
        short, wide, known = self.loose.get(SHORT, set()), self.loose.get(BITS), self.spec.get("decoding", {})
        word = ["short"]*bool(known.get("short") or short-{"constructor"}) or ["short constructor"]*bool(known.get("created") or short)
        return "decodes "+" ".join(word+["wide"]*bool(known.get("wide") or wide))+", as the first line of the contract"

    def half(self):
        """The branches that went only one way so far."""
        seen = Counter(pc for pc, _ in self.edges)
        return {pc for pc, n in seen.items() if n == 1}

    def pick(self):
        r = self.rng
        if self.next and r.random() < .5:
            return self.next.pop(0)
        if r.random() < .35 and (call := self.nearer()):
            return call
        if not self.corpus or r.random() < .55:
            return self.fresh()
        call = r.choice(self.corpus)
        k = r.randrange(len(call.args)+2+bool(self.b.asked))
        if k == len(call.args)+2:
            return call.but(answers=self.answers())
        if k < len(call.args):
            return call.but(args=[self.value(call.entry["inputs"][i]) if i == k else x for i, x in enumerate(call.args)])
        return call.but(sender=self.sender()) if k == len(call.args) else call.but(after=r.choice([1, 3600, 86400]))

    def nearer(self):
        """The call that got furthest in a method where none has succeeded, with one change, and mostly in the state of that time."""
        r, names = self.rng, [n for n in self.far if not self.done[n]["ok"]]
        if not names:
            return None
        _, call, seen, origin, state = self.far[r.choice(names)]
        if origin is self.origin and r.random() < .7:
            *old, self.path = state
            self.b.back(*old)
        # An entry of a table often belongs to the one who calls, and its value is the most that an argument may be.
        own = [(k, v) for (_, keys), v in self.b.store.read(self.kinds)[0].items() for k in keys if k in PEOPLE and v]
        if own and r.random() < .3:
            who, v = r.choice(sorted(own))
            numbers = [i for i, x in enumerate(call.entry["inputs"]) if re.fullmatch(r"uint\d+", x["type"])]
            k = r.choice(numbers) if numbers else None
            return call.but(sender=who, args=[min(r.choice([v, v, v//2, 1]), limit(call.entry["inputs"][i]["type"])-1) if i == k else x for i, x in enumerate(call.args)])
        asked_ = [(x.to, int.from_bytes(x.data[:4], "big")) for x in seen.calls if x.to in OTHERS and x.data]
        if asked_ and r.random() < .6:
            who, head = r.choice(asked_)
            if call.answers.get((who, head | HOW)):
                return call.but(answers=call.answers | {(who, head | HOW): 0})
            return call.but(answers=call.answers | {(who, head | r.choice([0, 0, 0, 1]) << 32): min(MAX, r.choice([0, 1, 1, self.b.node.now, self.number(MAX+1), self.number(MAX+1)]))})
        if call.args and r.random() < .7:
            k = r.randrange(len(call.args))
            return call.but(args=[self.value(call.entry["inputs"][i]) if i == k else x for i, x in enumerate(call.args)])
        return call.but(sender=self.sender(), after=r.choice([call.after, 1, 86400]))

    def learn(self, call, seen):
        """New branches make a call worth changing. A comparison tells what a value should have been."""
        new = {tuple(x) for x in seen.trace["j"]}-self.edges
        for x in seen.calls:
            if x.to in OTHERS:
                self.b.asked.add((x.to, int.from_bytes(x.data[:4], "big")))
        self.edges |= new
        self.passed[call.entry["signature"]] |= {pc for pc, _ in seen.trace["j"]}
        if new:
            self.corpus.append(call)
        compared = [(int(a, 16), int(b, 16)) for _, a, b in seen.trace["c"][-12:]]
        self.numbers = (self.numbers+[x for pair in compared for x in pair if 2 < x])[-300:]
        # A value of the state that the code compares with another one can often be set by another method.
        kept = set(self.b.store.words.values())
        self.numbers += [b for x, y in compared for a, b in ((x, y), (y, x)) if a in kept and b > 2 and b not in kept for _ in range(5)]
        if seen.ok or not (new or self.rng.random() < .2) or len(self.next) > 12:
            return
        ideas = []
        if new:
            ideas += [call.but(args=[limit(t["type"])-1 if j == i else z for j, z in enumerate(call.args)])
                      for i, t in enumerate(call.entry["inputs"]) if re.fullmatch(r"uint\d+", t["type"])]
        for a, b in {p for x, y in compared for p in ((x, y), (y, x)) if x != y}:
            for i, v in enumerate(call.args):
                if v == a and not isinstance(v, (bytes, list)):
                    ideas += [call.but(args=[x if j == i else z for j, z in enumerate(call.args)]) for x in {b, max(b-1, 0), b+1} if x < limit(call.entry["inputs"][i]["type"])]
            # As in `total + n < 2^256`, and in `total + n <= cap`: the argument is a part of one side.
            for i, t in enumerate(call.entry["inputs"]):
                if t["type"].startswith("uint") and "[" not in t["type"] and abs(a-b) < 2**255 and self.rng.random() < .5:
                    x = call.args[i]+b-a
                    if 0 <= x < limit(t["type"]):
                        ideas.append(call.but(args=[x if j == i else z for j, z in enumerate(call.args)]))
            for k, v in call.answers.items():
                if v == a and k[1] >> 32 < 4:
                    ideas += [call.but(answers=call.answers | {k: x}) for x in {b, b+1, max(b-1, 0)} if x <= MAX]
            if call.sender == a and 0 < b < 2**160:
                ideas.append(call.but(sender=b))
            if a == self.b.node.now and a < b < a+2**32:
                ideas.append(call.but(after=b-a+1))
            if a == call.value and b < 10**21:
                ideas.append(call.but(value=b))
        self.next += self.rng.sample(ideas, min(len(ideas), 6 if new else 2))

    def smaller(self, call):
        for k, v in call.answers.items():
            for x in (0, 1, v//2**64, v//1000, v//2, v-1) if k[1] < SIZE else ():
                if 0 <= x < v:
                    yield call.but(answers=call.answers | {k: x})
        for i, (v, t) in enumerate(zip(call.args, call.entry["inputs"])):
            if isinstance(v, int) and t["type"] not in ("address", "bool"):
                for x in (0, 1, 2, 10, v//2**64, v//1000, v//2, v-1):
                    if 0 <= x < v:
                        yield call.but(args=[x if j == i else z for j, z in enumerate(call.args)])
        if call.value:
            yield call.but(value=0)
        if call.after > 1:
            yield call.but(after=1)

    def note(self, call, seen, before, wrong, run):
        """Keep a difference with the smallest call that shows it."""
        b, name = self.b, call.entry["signature"]
        same = lambda w: w and (w["kind"], re.sub(r"\(.*?\)", "", str(w.get("field", w.get("why", ""))))) == key[1:]
        key = wrong and (name, wrong["kind"], re.sub(r"\(.*?\)", "", str(wrong.get("field", wrong.get("why", "")))))
        if wrong and key not in self.found and sum(k[0] == name for k in self.found) < 4:
            best, tries, going = (call, seen, before, wrong), 0, True
            while going and tries < 40:
                going = False
                for c in self.smaller(best[0]):
                    tries += 1
                    s, old, _, w = run(c)
                    if same(w):
                        best, going = (c, s, old, w), True
                        break
            c, s, old, w = best
            names = Names(self.build, self.spec, b.at)
            self.found[key] = {"method": name, **w, "call": self.shown(names, c, s), "state": self.around(names, old, s)}
            if not b.confirmed(c.sender, c.data(), c.value, s):
                self.found[key]["unsure"] = "a mined transaction does something else"

    def step(self, call):
        b, start = self.b, self.b.node.now
        # Where something new happened, more may follow. Without news for a while the test goes back to such a state.
        known, here = (len(self.edges), len(self.tried)), (b.store.words, b.balance, self.path)

        def run(c):
            b.node.now = start+c.after
            return self.judged(c)
        seen, before, after, wrong = run(call)
        name = call.entry["signature"]
        self.done[name]["ok" if seen.ok else "reverted"] += 1
        if not seen.ok:
            self.why[name][seen.data] += 1
            if not self.done[name]["ok"] and not call.sloppy() and (way := len({pc for pc, _ in seen.trace["j"]})) >= self.far.get(name, (0,))[0]:
                self.far[name] = way, call, seen, self.origin, here
        self.done[name]["different"] += wrong is not None
        self.samples[name].append((call, start+call.after, before, after, seen))
        self.learn(call, seen)
        self.note(call, seen, before, wrong, run)
        if (old := self.ends.get((name, seen.trace["p"]))) is None or old[0].sloppy() and not call.sloppy():
            self.ends[name, seen.trace["p"]] = call, seen, before, wrong
        if seen.ok and name in self.methods and name not in self.good:
            # Once for each method: the same call with calldata that a strict reader refuses.
            for d in [-1]*bool(call.args)+[i for i, t in enumerate(call.entry["inputs"]) if limit(t["type"]) < 2**256 and not parts(t)]:
                b.node.now = start+call.after
                if (odd := call.but(dirty=d)).sloppy():
                    seen_, before_, _, wrong_ = self.judged(odd)
                    self.note(odd, seen_, before_, wrong_, lambda c: self.judged(c))
        if seen.ok:
            self.good[name] = call
            if call.sloppy() is None and (name not in self.ways or len(self.path) < len(self.ways[name][1])):
                self.ways[name] = self.origin, self.path, (call, start+call.after)
            self.path = [*self.path, (call, start+call.after)]
            if name in self.methods:
                self.visit(call, seen, start)
        b.node.now = start+call.after
        b.keep(seen)
        if after != before or b.balance != here[1]:
            self.states.append((after, b.balance))
        self.quiet += 1
        if known != (len(self.edges), len(self.tried)):
            self.quiet, self.saved = 0, [*self.saved, here, (b.store.words, b.balance, self.path)][-60:]
        elif self.quiet > 30 and self.saved:
            self.quiet = 0
            *old, self.path = self.rng.choice(self.saved)
            b.back(*old)

    def shown(self, names, c, seen=None):
        out = {"from": names.people.get(c.sender, hex(c.sender))}
        if c.args:
            out["args"] = {t.get("name") or f"a{i}": names.value(t["type"], v) for i, (t, v) in enumerate(zip(c.entry["inputs"], c.args))}
        used = {(x.to, int.from_bytes(x.data[:4], "big")) for x in seen.calls} if seen else set()
        for who, head in sorted(used & self.b.asked):
            how = c.answers.get((who, head | HOW), 0)
            many = len(names.calls[head]["outputs"]) if head in names.calls else 1
            words = [names.value(None, c.answers.get((who, head | i << 32), 0)) for i in range(many)]
            out.setdefault("answers", {})[f"{OTHERS[who]}.{names.calls[head]['name'] if head in names.calls else hex(head)}"] = \
                "reverts" if how == 1 else {"reverts with": words} if how == 4 else "nothing" if how == 2 else "calls back" if how == 3 else words[0] if many == 1 else words
        return out | ({"value": c.value} if c.value else {}) | ({"calldata": "one byte too short" if c.dirty < 0 else f"bits above {c.entry['inputs'][c.dirty].get('name') or f'a{c.dirty}'}"} if c.dirty is not None else {})

    def around(self, names, state, seen):
        """The fields of the state that a call with these hashes can have read, and the plain ones."""
        near = {(p["field"], keys) for h in seen.trace["h"] for d in [digest(bytes.fromhex(h.removeprefix("0x")))]
                for step in {p.get("offset", 0) for p in self.b.places} for p, keys in self.b.store.locate(d+step)}
        return {names.field(*k): names.value(self.kinds.get(k[0]), v) for k, v in sorted(state.items(), key=str) if k in near or not k[1]}


def creation(build, given, comparison):
    """Arguments of the constructor: those of the user, or a guess."""
    e = next((e for e in build["abi"] if e["type"] == "constructor"), {"inputs": []})
    if given is None:
        # The address of another contract is more useful than one of a person, if the code calls any.
        comparison.theme, comparison.creating = [*OTHERS] if comparison.calls_out and comparison.rng.random() < .9 else [], True
        args = [comparison.value(t) for t in e["inputs"]]
        comparison.creating = False
        return e, args

    def read(t, x):
        if p := parts(t):
            return [read(p[0], y) for y in x]
        if t["type"] == "tuple":
            return [read(c, y) for c, y in zip(t["components"], x)]
        if t["type"] == "string":
            return x.encode()
        if t["type"] == "bytes":
            return bytes.fromhex(x.removeprefix("0x"))
        return {n: a for a, n in PEOPLE.items()}.get(x) or int(x, 0) if isinstance(x, str) else int(x)
    return e, [read(t, x) for t, x in zip(e["inputs"], json.loads(given), strict=True)]


def told(args):
    """The arguments as the specification takes them: a text as a number, a list as its elements."""
    return [y for v in args for y in (told(v) if isinstance(v, (list, tuple)) else [int.from_bytes(v, "big")+sum(256**k for k in range(len(v))) if isinstance(v, bytes) else v])]


def created(c, args, value=0, dirty=None):
    """Compare the constructor. The first difference, as for a call."""
    b, spec = c.b, c.spec
    e = next((e for e in c.build["abi"] if e["type"] == "constructor"), {"inputs": [], "type": "constructor"})
    raw = soiled(encode(e["inputs"], args), dirty)
    seen = b.deploy(next(iter(PEOPLE)), raw, value)
    if not c.made:
        return seen, None
    call = Call(e, args, next(iter(PEOPLE)), value, 1, dirty)
    if dirty is not None and (args := accepted(spec, e["inputs"], raw, "created")) is None:
        if seen.ok:
            c.loose[SHORT if dirty == -1 else BITS].add("constructor")
        return seen, None
    names, world = Names(c.build, spec, b.at), b.world()
    Traced.tried, Traced.requests = c.tried, [x for x in seen.calls if not 0 < x.to < 0x20]
    world.next, world.ether = (b.at or 1)-1, {next(iter(PEOPLE)): 10**24}
    given = told(args)
    draft = bytes_ = None
    try:
        at = world.deploy(spec, next(iter(PEOPLE)), *given, value=value)
    except (Unjudged, Another, Entered, Inside, Early) as x:
        draft, bytes_, kind = (names.request(*x.wanted) if isinstance(x, Another) else str(x)), "another call", "call"
    except simulate.Stuck as x:
        draft, bytes_, kind = f"breaks a rule: {x}", "succeeds" if seen.ok else "reverts", "invariant"
    except simulate.Revert as x:
        if seen.ok:
            draft, bytes_, kind = f"reverts: {x}", "succeeds", "status"
        elif seen.data != refusal(spec, x.why):
            draft, bytes_, kind = names.reason(refusal(spec, x.why)), names.reason(seen.data), "reason"
    else:
        after, _ = b.store.read(c.kinds)
        new = {k: v for k, v in world.at[at].state.items() if v}
        logs = [c.log(b.at, x[1:]) for x in world.logs]
        if not seen.ok:
            draft, bytes_, kind = "succeeds", f"reverts: {names.reason(seen.data)}", "status"
        elif wrong := sorted((k for k in set(new) | set(after) if new.get(k, 0) != after.get(k, 0)), key=str):
            k, kind = wrong[0], "state"
            draft, bytes_ = (f"{names.field(*k)} = {names.value(c.kinds.get(k[0]), s.get(k, 0))}" for s in (new, after))
        elif logs != seen.logs:
            draft, bytes_, kind = "; ".join(map(names.log, logs)) or "no event", "; ".join(map(names.log, seen.logs)) or "no event", "event"
    c.done["constructor"]["ok" if seen.ok else "reverted"] += 1
    if draft is None:
        return seen, None
    c.done["constructor"]["different"] += 1
    return seen, {"method": "constructor", "kind": kind, "draft": draft, "bytes": bytes_, "call": c.shown(names, call), "state": {}}


def installed(c, a, real=None):
    """A new contract with other arguments each time, unless they are given. An attempt that fails is changed in one place,
    as long as it gets no less far."""
    b, best, far = c.b, c.good.get("constructor"), -1
    if best and not c.odd:      # once: arguments that a strict reader refuses
        c.odd, inputs = True, next((e["inputs"] for e in c.build["abi"] if e["type"] == "constructor"), [])
        b.tell(best[1])
        for d in [-1, *(i for i, t in enumerate(inputs) if limit(t["type"]) < 2**256)] if inputs and not any(map(dynamic, inputs)) else ():
            if wrong := created(c, best[0], dirty=d)[1]:
                c.found.setdefault(("constructor", "calldata", d), wrong)
    for left in reversed(range(200 if c.calls_out else 1 if a.args or real else 80)):
        e, args = creation(c.build, None if real else a.args, c)
        args, answers = real or args, {}
        if best and c.calls_out and args+[*b.asked] and c.rng.random() < .9:
            old, answers = best
            fresh, k = c.answers(), c.rng.randrange(len(args)+len(b.asked)) if not (real or a.args) else len(args)+c.rng.randrange(len(b.asked) or 1)
            args = [y if i == k else x for i, (x, y) in enumerate(zip(old, args))]
            # Only one method of one contract answers something else.
            some = dict(enumerate(sorted(b.asked))).get(k-len(args))
            if not left and "constructor" in c.good:
                (args, answers), some = c.good["constructor"], None
            answers = {x: v for x, v in answers.items() if (x[0], x[1] % 2**32) != some} | {x: v for x, v in fresh.items() if (x[0], x[1] % 2**32) == some and x[1] < SIZE}
        b.tell(answers)
        if not c.origin:    # Ether is refused or accepted whatever else happens.
            wrong = created(c, args, 1)[1]
            if wrong and wrong["kind"] == "status":
                c.found.setdefault(("constructor", "ether"), wrong | {"try": "constructor(...) payable"})
        seen, wrong = created(c, args)
        if wrong:
            c.found.setdefault(("constructor", wrong["kind"]), wrong)
        if seen.ok:
            c.good["constructor"] = args, answers
            c.origin, c.path = (args, answers, b.node.now), []
            c.states.append((b.store.read(c.kinds)[0], b.balance))
            return
        b.asked |= {(x.to, int.from_bytes(x.data[:4], "big")) for x in seen.calls if x.to in OTHERS}
        if len(seen.trace["j"]) >= far:
            best, far = (args, answers), len(seen.trace["j"])
        c.numbers += [int(x, 16) for pair in seen.trace["c"][-12:] for x in pair[1:]]
    raise ValueError("the constructor reverts with "+Names(c.build, None, 0).reason(seen.data)+". Give its arguments, for example --args '[\"alice\", 1000]'")


def ruled(source, rules):
    """The draft with these lines behind its fields."""
    lines = source.split("\n")
    behind = next(i for i, x in enumerate(lines) if re.match(r"\s*(event|error|constructor|external|receive|abi)\b", x))
    return "\n".join([*lines[:behind], *("  "+x for x in rules), *lines[behind:]])


def invariants(c, name, source, wanted=()):
    """Suggest conservation and ether coverage rules that held in every observed state. WANTED tables
    need fewer examples because an open proof asks for a bound. Only a proof can establish a rule."""
    kinds = {t["name"]: (t["value"], t["keys"]) for t in c.spec["tables"]}
    number = lambda x: isinstance(x, list) and x[0] == "word" or x in ("uint", "bool")
    known, out = {tuple(map(str, i["rule"][1:])) for i in c.spec["invariants"] if i["rule"][0] == "sum"}, []
    credits = {s["table"] for s in effects(c.spec) if s["op"] == "write" and s["change"] == ["add", ["ctx", "value"]]
               and kinds[s["table"]][1] == ["address"]}

    def suggest(rule, why):
        _, said, *_ = described(name, ruled(source, [rule]))
        if not said:
            out.append({"line": rule, "why": why})

    for table in (t for t, (v, k) in kinds.items() if k and number(v)):
        rows = [[v for (n, _), v in s.items() if n == table] for s, _ in c.states]
        sums = list(map(sum, rows))
        totals = set(sums)
        if table not in wanted and (len(totals) < 4 or max(map(len, rows)) < 2):
            continue
        why = f"held in all {len(sums)} states seen" + f", with {len(totals)} different totals. An open proof needs a bound for this sum"*(table in wanted)
        # Ether may also arrive without running the contract. The language admits one coverage rule.
        if credits == {table} and not c.spec.get("owes") and any(sums) and all(a <= ether for a, (_, ether) in zip(sums, c.states)):
            suggest(f"invariant sum({table}) <= self.balance", why)
        for total in (t for t, (v, k) in kinds.items() if not k and number(v) and v != "bool"):
            if (table, str(["read", total, []])) not in known and all(a == s.get((total, ()), 0) for a, (s, _) in zip(sums, c.states)):
                suggest(f"invariant sum({table}) == {total}", why)
    return out


def reentry(c):
    """Who can enter while a method waits for a call, where the draft and the bytes do not agree."""
    out, asked_ = [], {m["name"]: m for m in asked(c.spec)}
    for (method, during, real), names in sorted(c.entered.items()):
        row = {"method": method, "kind": "reentry", "field": f"calls during {during}", "was": "-", "draft": "refuses" if real else "lets in "+", ".join(sorted(names)),
               "bytes": "lets in "+", ".join(sorted(names)) if real else "refuses", "call": {}, "state": {}}
        if real and during != "send" and "receive" not in names:
            # A method that succeeds alone and fails here is behind a lock.
            locked = c.locked.get((method, selector(asked_[during]["signature"]).to_bytes(4, "big")), set())
            row["try"] = f"call ... during ({', '.join(sorted({m['name'] for m in c.spec['methods']}-locked | names))})" if locked-names else "call ... during any"
            if locked-names:
                row["locked"] = sorted(locked-names)
        out.append(row)
    return out+[{"method": ", ".join(sorted(names)), "kind": "calldata", "draft": "refuses "+what, "bytes": "accept it", "call": {}, "state": {},
                 **({"try": c.decodes()} if what in (SHORT, BITS) else {})} for what, names in sorted(c.loose.items())]


def placed(work, spec):
    """The place of each field, by lift.json and link.json, and the fields that have none."""
    lifted, link, places, lost = json.loads((work/"lift.json").read_text()), json.loads((work/"link.json").read_text()), [], {}
    kinds = {x["name"]: x for x in lifted["tables"]}
    fixed = {x["name"]: x for x in lifted.get("fixed", [])}
    for t in spec["tables"]:
        x = fixed.get(link.get("tables", {}).get(t["name"], t["name"]))
        if x and not t["keys"] and (not x["places"] or x["places"][0][1] == 32):
            # Solidity leaves places for it in the code, Vyper puts it behind the code.
            at, size = x["places"][0] if x["places"] else (lifted["runtime"]["size"]+x["behind"], x["size"])
            places.append({"field": t["name"], "code": at, "bytes": size})
            continue
        text = isinstance(t["value"], list) and t["value"][0] == "text"     # `Store.text` finds the words of a text of any length from the first one
        try:
            layout, where = files.entries(lifted, spec | {"tables": [t | {"value": ["text", 31]} if text else t]}, link)
        except files.Unlinked as e:
            lost[t["name"]] = str(e)
            continue
        if not layout["entries"]:
            lost[t["name"]] = f"{t['name']}: a value of more or less than one word in the code"
            continue
        [row], p = layout["entries"], next(iter(where.values()))
        plain = "scalar" in row
        places.append({"field": t["name"], "root": row["scalar"][p["field"]] if plain else row["root"], "steps": [] if plain else row["steps"],
                       "offset": 0 if plain else p["field"], "shift": p.get("shift", 0), "bits": p.get("bits", 256)})
    return places, lost


def run(work, a):
    import core_prove
    began, build = time.time(), json.loads((work/"build.json").read_text())
    lifted, file = json.loads((work/"lift.json").read_text()), work/f"{build['contract']}.hence"
    source = file.read_text()
    spec, wrong, undone, made, lines = described(build["contract"], source)
    report = {"contract": build["contract"], "build": build.get("build", "")} | ({"absent": build["absent"]} if build.get("absent") else {})
    if wrong:
        return finish(work, report | {"verdict": "unread", "error": wrong}, a)
    places, unlinked = placed(work, spec)
    if unlinked:    # Nothing can be said about the methods that use them.
        for m in [*spec["methods"], *([spec["constructor"]] if made else [])]:
            if used := next((f for f in unlinked if json.dumps(f) in json.dumps(m["body"])), None):
                name = m.get("signature", "constructor")
                undone.append({"line": m.get("line", 0), "method": name, "why": "it uses "+unlinked[used]})
                made = made and name != "constructor"
        spec["methods"] = [m for m in spec["methods"] if not any(m["signature"] == u["method"] for u in undone)]
    calls_out = any(x["kind"] != "delegatecall" for x in lifted["calls"])
    creation, c, real = files.image(work/"creation.hex"), None, None
    if "arguments" in build:
        real = decode(next((e["inputs"] for e in build["abi"] if e["type"] == "constructor"), []), bytes.fromhex(build["arguments"]))[0]
    # The draft has a value from the code as a constant, if it is no word. That holds for the arguments of this one contract only.
    bound = real if any(x["name"] in unlinked for x in lifted.get("fixed", [])) else None
    rounds = 1 if a.args else 4
    if not Path(chain.ANVIL).exists():
        raise ValueError(f"the comparison runs on Anvil, a part of Foundry, and {chain.ANVIL} does not exist. See https://getfoundry.sh")
    with chain.anvil() as node:
        for i in range(rounds):
            before, c = c, Comparison(Bytes(node, build, files.image(work/"runtime.hex"), creation, places), spec, made, a.seed*1000+i)
            c.calls_out = calls_out
            if before:
                c.edges, c.found, c.done, c.tried, c.lost, c.numbers, c.passed, c.states = before.edges, before.found, before.done, before.tried, before.lost, before.numbers, before.passed, before.states
                c.entered, c.loose, c.good, c.visits, c.locked, c.ways, c.ends = before.entered, before.loose, before.good, before.visits, before.locked, before.ways, before.ends
                c.b.asked, c.why, c.far = before.b.asked, before.why, before.far
            # The constructor with several arguments. The last contract lives longer.
            for _ in range(1 if a.args or bound else 8):
                installed(c, a, bound)
            if real and i == 0 and not c.calls_out and not bound:
                installed(c, a, real)
            for _ in range(a.calls//rounds):
                c.step(c.pick())
        shown = core_prove.examples(c) if a.prove else None
    todo = [n for n in c.done if n not in c.methods and n[0] != "(" and n != "constructor"]+([] if made else ["constructor"])
    # Methods that the draft does not even mention.
    undone += [{"line": 0, "method": n, "why": "the draft does not have this method"} for n in todo if not any(u["method"].split("(")[0].split()[-1] == n.split("(")[0] for u in undone)]
    # What a method does wrong when it is called alone, it does during another call too.
    alone = {x["method"].split("(")[0] for x in c.found.values() if "inner" not in x}
    c.found = {k: x for k, x in c.found.items() if x.pop("inner", None) not in alone}
    for x in c.found.values():
        if m := re.fullmatch(r".*reverts: (\w+) leaves its type", str(x["draft"])):
            x["try"] = f"the code does not check this sum and wraps around: {m[1]} = (...) % 2^256. If no state can get there, an invariant has to say so"
    untried, half = {}, c.half()
    for line, what in sorted({x for m in [*spec["methods"], *([spec["constructor"]] if made else [])] for x in statements(m["body"])}-c.tried):
        untried.setdefault(line, [source.split("\n")[line-1].strip()]).append(what)
    # Where no call of a method succeeds, the reasons say more than a list of all its statements.
    unreached, names = [], Names(c.build, spec, c.b.at)
    for m in spec["methods"]:
        lines_ = {x for x, _ in statements(m["body"]) if x in untried}
        if c.done[m["signature"]]["ok"] == 0 and len(lines_) > 1:
            unreached.append({"method": m["signature"], "statements": len(lines_), "reverts": {names.reason(d): k for d, k in c.why[m["signature"]].most_common(4)}})
            untried = {k: v for k, v in untried.items() if k not in lines_}
    rows = {n: ("open" if n in todo else "different" if x["different"] else "same" if x["ok"] or n[0] == "(" else "never succeeded")
            + f", {x['ok']} succeed, {x['reverted']} revert"+(f", {x['different']} differ" if x["different"] else "")
            for n, x in sorted(c.done.items()) if x["ok"]+x["reverted"]}
    report |= {"verdict": "different" if c.found or c.entered or c.loose else "open" if todo or unlinked or lifted["problems"] else "partly" if untried or unreached else "same",
               "calls": sum(x["ok"]+x["reverted"] for x in c.done.values()), "seconds": round(time.time()-began, 1),
               "branches": {"both ways": len({pc for pc, _ in c.edges})-len(half), "one way": len(half)}, "methods": rows,
               "differences": sorted([*c.found.values(), *reentry(c)], key=lambda x: (x["kind"] == "reason", x["method"]))}
    for name, rest in (("open", undone), ("proposals", invariants(c, build["contract"], source)), ("untried", [{"line": n, "text": text, "never": what} for n, (text, *what) in untried.items()]), ("unreached", unreached), ("unlinked", unlinked),
                       ("problems", [p for p in lifted["problems"] if p["method"] not in todo]), ("slots without a field", {hex(s): m for s, m in list(c.lost.items())[:10]})):
        if rest:
            report[name] = rest
    if a.prove:
        # Differences that no draft can remove yet, such as calldata that is too short, do not stop a proof.
        bad = {d["method"] for d in report["differences"] if d["kind"] != "calldata"}
        rest = [m for m in spec["methods"] if m["signature"] not in bad]
        waits = waiting(source, rest, [*bad, *(u["method"] for u in undone)]) if bad or undone else {}
        whole, rules = made and not todo and not unlinked and not bad, [x["line"] for x in report.get("proposals", [])]
        # Equations that held in every state seen say more than the draft and often carry its proof. So a new draft gets them at
        # once if they are proved. A draft that somebody works on is only tried with them if an open goal asks for a bound.
        added = whole and a.fresh and rules and core_prove.instead(work, file, ruled(source, rules), shown, c, a)
        if added and added["status"] == "verified":
            report["proof"] = added | {"added": rules}
        elif good := [m["signature"] for m in rest if m["signature"] not in waits]:
            report["proof"] = core_prove.proof(work, file, lines, good, whole, shown, c, a)
        else:
            report["proof"] = {"status": "waits", "why": "no method of the draft agrees with the bytes yet"}
        waits = waiting(source, rest, [*bad, *(u["method"] for u in undone)], True) if waits else {}
        if c.spec["invariants"] and "proved" in report["proof"]:
            report["proof"]["if"] = ", if all other methods keep the invariants"
        report["proof"].setdefault("open", []).extend({"method": n, "path": "", "goal": why} for n, why in waits.items())
        # A sum without a check of its own is only right if something bounds the table.
        unbounded = {m[1] for x in report["proof"]["open"] if (m := re.search(r'% 2\^256 = .*?s "([\w.]+)"', x["goal"]))}
        known = {x["line"] for x in report.get("proposals", [])}
        if more := [x for x in invariants(c, build["contract"], source, unbounded) if x["line"] not in known]:
            report["proposals"] = [*report.get("proposals", []), *more]
        needed = [x["line"] for x in report.get("proposals", []) if any(f"sum({t})" in x["line"] for t in unbounded)]
        if needed and report["proof"]["status"] == "rejected" and not (added and set(needed) == set(rules)):
            better = core_prove.instead(work, file, ruled(source, needed), shown, c, a)
            if better["status"] == "verified":
                report["proof"] = better | {"added": needed} if a.fresh else report["proof"] | {"with": needed}
        if report["proof"]["status"] == "verified":     # The proof covers every statement, also those that no call has reached.
            report = {k: x for k, x in report.items() if k not in ("untried", "unreached", "proposals")} | {"verdict": "verified"}
    return finish(work, report, a)


def finish(work, report, a):
    (work/"report.json").write_text(json.dumps(report, indent=1)+"\n")
    code = 0 if report["verdict"] == "verified" or not a.prove and report["verdict"] in ("same", "partly") else 1
    if a.json:
        print(json.dumps(report))
        return code
    print(f"{report['contract']}: {report['verdict']}"+(f", {report['calls']} calls in {report['seconds']} s, branches of the code: {report['branches']['both ways']} went both ways, "
          f"{report['branches']['one way']} one way" if "calls" in report else f": {report['error']}"))
    if "absent" in report:
        print(f"NOT IN THE CODE {', '.join(report['absent'])}. Is this the ABI of another contract, or of the code behind a proxy?")
    for n, x in report.get("methods", {}).items():
        print(f"  {n}: {x}")
    for d in report.get("differences", []):
        if d["kind"] in ("reentry", "calldata"):
            print(f"DIFFERENT {d['method']}, {d.get('field', 'calldata')}\n  draft: {d['draft']}\n  bytes: {d['bytes']}"+(f"\n  try:   {d['try']}" if "try" in d else ""))
            continue
        print(f"DIFFERENT {d['method']}, {d['kind']}"+(f" {d['field']}" if d["kind"] == "inside" else f" of {d['field']}, before {d['was']}" if "field" in d else ""))
        print(f"  draft: {d['draft']}\n  bytes: {d['bytes']}\n  call:  {json.dumps(d['call'])}\n  state: {json.dumps(d['state'])}"+(f"\n  try:   {d['try']}" if "try" in d else ""))
    for u in report.get("open", []):
        print(f"OPEN line {u['line']}, {u['method']}: {u['why']}")
    for u in report.get("unreached", []):
        print(f"UNREACHED {u['method']}, {u['statements']} statements, no call has succeeded: "+", ".join(f"{k} times {why}" for why, k in u["reverts"].items()))
    for u in report.get("untried", []):
        print(f"UNTRIED line {u['line']} never {' and never '.join(u['never'])}: {u['text']}")
    if proof := report.get("proof"):
        print(f"PROOF {proof['status']}"+(f", proved{proof.get('if', '')}: {', '.join(proof['proved']) or 'nothing'}" if "proved" in proof else "")+(f" in {proof['seconds']} s" if "seconds" in proof else "")+(f": {proof['why']}" if "why" in proof else f": {proof['uncalled']}" if "uncalled" in proof else ""))
        if "added" in proof:
            print("  The draft has these lines now, and they are proved as well: "+", ".join(proof["added"]))
        if "with" in proof:
            print("  With these lines in the draft everything is proved: "+", ".join(proof["with"]))
        for x in proof.get("open", []):
            print(f"  {x['method']}, {x['path']}: {x['goal']}"+"".join(f"\n    {k}: {json.dumps(x[k]) if not isinstance(x[k], str) else x[k]}" for k in ("so", "taken by", "example", "hint") if k in x))
    for p in report.get("proposals", []):
        print(f"PROPOSAL {p['line']}: {p['why']}")
    for p in report.get("problems", []):
        print(f"PROBLEM {p['method']}, pc {p['pc']}: {p['why']}")
    for k in ("unlinked", "slots without a field"):
        for name, why in report.get(k, {}).items():
            print(f"{k.upper()} {name}: {why}")
    return code
