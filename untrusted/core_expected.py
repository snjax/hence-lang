"""What a specification says about the example calls of a report, for a comparison with Anvil.

`Expected` runs the calls in the interpreter of tests/core/spec/simulate.py, which shares no code with the compiler
or the checker. A client can show all that it says: what every call returns, the calls to other contracts with their
arguments and ether, the events, the ether of every address and the whole storage of the contracts.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "tests/core/spec")]
import core
import simulate
from simulate import Contract, Revert, Stuck, World
Plain = simulate.Run
import test_core_stock as stock_test
from test_core_stock import decoded
from backend.core import interp, upgrade
from backend.core.evm import selector
from backend.core.layout import FORCED, hash_words

RICH = 10**27


class Run(stock_test.Run):
    """The run of the comparison with random calls. Where that one cannot find an unknown value of the state, this one
    takes the value of the chain, and every rule judges it."""

    def commit(self, first):
        try:
            super().commit(first)
        except stock_test.Unjudged:
            self.w.taken += 1
            Plain.commit(self, first)

    def outside(self, s, ev):
        self.w.step = s
        if s["op"] == "send" and (target := ev(s["target"])) not in self.w.at:
            self.w.frames.append(("call", self.ctx["self"], target, ev(s["value"]), b"", b""))
        return super().outside(s, ev)


simulate.Run = Run


class Partner:
    """A called contract without a specification. It answers with one word, or with another one for some methods. Before
    that it calls back, once in a transaction. `back` is a method, its arguments and the ether that it adds, or None. After a
    call of the first method in `later`, the second one answers the word there. The answer is WIDTH times the word."""
    spec = {"name": "partner", "receive": None, "methods": []}

    def __init__(self, answer, back=None, replies=(), later=None, width=4):
        self.answer, self.back, self.replies, self.later, self.width = answer, back, dict(replies), later, width
        self.state, self.running, self.asked, self.moved = {}, False, False, False

    def says(self, name):
        asked = None if name == "receive" else selector(name)
        if self.later:
            first, second, word = self.later
            self.moved |= asked == first
            if self.moved and asked == second:
                return word
        return self.replies.get(asked, self.answer)


class Expected(World):
    """The contract ME and those that it creates. A specification also has the families of its package, which say where
    the storage stands. `plans` holds the specifications of the created contracts by name."""

    def __init__(self, me, plans):
        super().__init__()
        self.me, self.plans = me, plans
        self.creation = {}
        self.frames, self.nonces, self.rest, self.taken, self.step = [], {}, {}, 0, None

    # --- Transactions. A Revert or Stuck says why the specification does not allow one ---

    def begin(self, sender):
        self.frames, self.logs, self.step = [], [], None
        self.ether[sender] = RICH

    def create(self, spec, sender, args, value):
        self.begin(sender)
        self.deploy(spec, sender, *args, value=value)

    def transact(self, sender, name, args, value, partners):
        self.begin(sender)
        self.at = {a: c for a, c in self.at.items() if isinstance(c, Contract)} | partners
        self.ether |= {a: RICH for a, p in partners.items() if p.back and p.back[2]}
        self.call(sender, self.me, name, *args, value=value)

    def replace(self, sender, spec, place, data):
        """The upgrade to the code at PLACE by a call with DATA. What only the first version has stays in the storage."""
        self.begin(sender)
        self.frames.append(("call", sender, self.me, 0, data, b""))
        old = self.at[self.me]
        homes = {home(d, f) for d in spec["families"] if not d["name"].startswith(upgrade.OLD) for f in d["fields"]}
        rest = {slot: v << shift for slot, shift, at, v in cells(old) if at not in homes}
        self.upgrade(sender, self.me, spec)
        self.rest = {self.me: rest | {upgrade.SEAT: (2 << 160) + place}}

    # --- The parts of the interpreter that differ ---

    def deploy(self, spec, sender, *args, value=0):
        address, data = self.me, b""
        if sender in self.at:
            data = self.creation[spec["name"]] + stock_test.encoded(spec["constructor"]["inputs"], args)
            nonce = self.nonces.get(sender, 1)
            self.nonces[sender], address = nonce + 1, interp.create_address(sender, nonce)
        self.next = address - 1
        self.frames.append(("create", sender, address, value, data, b""))
        return super().deploy(spec, sender, *args, value=value)

    def message(self, sender, address, name, args, value):
        n, step, target = len(self.frames), self.step, self.at.get(address)
        self.frames.append(None)
        plain = {"inputs": [], "outputs": [], "view": False}
        if isinstance(target, Partner):
            method = plain if name == "receive" else step["method"]
            self.pay(sender, address, value)
            self.back(target, sender, address, method, value)
            reply = interp.encode(target.says(name)) * target.width
            out = decoded(method["outputs"], reply)
            if out is None:
                raise Revert("malformed answer")
            out = tuple(out)
        else:
            out = super().message(sender, address, name, args, value)
            method = plain if name == "receive" else next(m for m in target.spec["methods"] if name in (m["name"], m["signature"]))
            reply = stock_test.answered(method, out)
        data = b"" if name == "receive" else interp.encode(selector(method["signature"]))[28:] + stock_test.encoded(method["inputs"], args)
        # The caller declares whether it only reads. People and partners always make a plain call.
        quiet = name != "receive" and step is not None and isinstance(self.at.get(sender), Contract) and step["method"]["view"]
        self.frames[n] = ("view" if quiet else "call", sender, address, value, data, reply)
        return out

    def back(self, target, sender, address, method, value):
        if target.back is None or target.asked:
            return
        if method["view"]:
            raise Revert("a called contract cannot write while it answers a view")
        target.asked = True
        name, args, more = target.back
        self.message(address, sender, name, args, 0 if more is None else value + more)

    # --- What a client has to show then ---

    def events(self):
        return [x for item in self.logs for x in stock_test.logs(self.at[item[0]].spec, item[0], [item])]

    def storage(self, address):
        out = dict(self.rest.get(address, {}))
        for slot, shift, _, v in cells(self.at[address]):
            out[slot] = out.get(slot, 0) | v << shift
        return out


def home(family, field):
    """What two versions share if a field keeps its place."""
    return family["class"], family.get("slot", family.get("base", family.get("tag"))), field["offset"]


def seat(families, name, keys):
    """Resolve a logical cell to one field. A scalar slice includes the table key in its name."""
    [(d, f)] = [(d, f) for d in families if not d["name"].startswith(upgrade.OLD) for f in d["fields"]
                if stock_test.table_key(f["name"], () if d["class"] == "scalar" else keys) == (name, keys)]
    if d["class"] == "scalar":
        slot = d["slot"] + f["offset"]
    elif d["class"] == "direct":
        slot = int(d["base"], 0) + int(d["stride"], 0) * f["offset"] + keys[0]
    elif d["class"] == "row":
        index = 0
        for bits, key in zip(d["keyBits"], keys, strict=True):
            index = (index << bits) + key
        slot = int(d["base"], 0) + int(d["stride"], 0) * f["offset"] + index
    else:
        words = (d["tag"] << 160 | keys[0], *keys[1:]) if d["tagBytes"] == 12 else (d["tag"], *keys)
        slot = (FORCED | hash_words(*words)) ^ f["offset"]
    return slot, f, home(d, f)


def cells(contract):
    """Slot, place in the word, home and value of all that is not zero and has a slot."""
    for (name, keys), v in stock_test.stored(contract.spec, contract.state).items():
        if name not in contract.spec["gone"] and "code" not in contract.spec["hints"]["places"].get(name, ()):
            slot, field, place = seat(contract.spec["families"], name, keys)
            yield slot, field["shift"], place, v


def standing(contract, runtime):
    """The code of this contract on the chain: the runtime of its package, with the fields that stand in it."""
    state, out = stock_test.stored(contract.spec, contract.state), bytearray(core.grown(runtime, contract.spec["hints"]))
    for name, at, n, keys in core.engraved(contract.spec["hints"], len(runtime)):
        out[at:at+n] = state.get((name, tuple(keys)), 0).to_bytes(n)
    return bytes(out)


class Solution:
    """The values of the chain for unknown ones. STORAGE holds the words of the contract."""
    def __init__(self, spec, storage):
        self.spec, self.storage = spec, storage

    def __getitem__(self, place):
        name, keys = place
        slot, field, _ = seat(self.spec["families"], name, keys)
        return self.storage.get(slot, 0) >> field["shift"] & (1 << field["bits"]) - 1
