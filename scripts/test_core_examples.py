#!/usr/bin/env python3
"""Play the example calls of every contract on Anvil and compare all that a client sees with the specification.

    python3 -B scripts/test_core_examples.py [--jobs N] [--prove] [SOURCE ...]

A reader takes two things from a report without looking at the theorem: that the example calls succeed, and that the gas
bound of a method is enough. So a client has to agree. The creation gets its bound and the cost of the transaction. A
call also gets what the called contracts and the constructors of created ones used, since the bound does not cover them.
The called contracts run the same code as in the search of Lean (Hence/Core/Exec/Tries.lean), written here once more. A
contract with a second version is created as the first one, called and upgraded.

The result, the calls to others and whether they are static, the events, the ether, the whole storage and the code of created
contracts have to be those of the specification, which
untrusted/core_expected.py interprets. scripts/test_core_stock.py does the same with random calls, but there no contract
calls another one. Here nothing is proved: the contracts are compiled, and the examples come from the search that also
makes those of a report. Only the second versions are built and verified, and with --prove all of them.

For every contract the comparison also has to notice wrong code, see untrusted/core_altered.py. The altered images run with
more gas than promised, so it has to see what they do.

At last come the worlds of untrusted/core_worlds.py, where real packages call each other and refuse. With --long there are
more of them, and more changes of each contract. Then the run takes much longer than a CI job should.
"""
import argparse
from dataclasses import dataclass, field, replace
import json
from multiprocessing import Pipe, Process
from multiprocessing.connection import wait
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts"), str(ROOT / "untrusted")]
import core
import core_altered
import core_small
import core_tries
from backend.core import chain, computed
from backend.core.evm import keccak
from core_corpus import CORPUS
from core_expected import RICH, Contract, Expected, Partner, Revert, Solution, Stuck, decoded, standing
from core_mutants import encoded

# Files without a contract that can be called, sources that the reader or the compiler refuses, and Safes, whose created
# contract stands in the same file: this test compiles the created ones from their own files. And FeeOnQuotient, whose supply
# is always zero, so that no call can succeed.
LEFT_OUT = {f"{x}.hence" for x in (
    "examples/core/properties/ShareLedger", "examples/core/properties/Allocation", "examples/core/tokens/FixedToken", "examples/core/tokens/TokenABI",
    "tests/core/unseen/DeadlineEscrow",
    "tests/core/unseen/MultiSig", "tests/core/unseen/earlier/NextD", "tests/core/unseen/Raffle", "tests/core/unseen/WrappedEther",
    "tests/core/unseen/third/Council", "tests/core/unseen/third/Safes", "tests/core/unseen/causes/CreatedAtOnce",
    "tests/core/unseen/causes/FeeOnQuotient")}
# Methods without an example in sources that cannot say so in their first line.
UNCALLED = {
    # A vote has to pass and its delay has to end first. With other contracts at the start the search finds this call. Such a
    # search is planned, and then this line has to go.
    "tests/core/unseen/third/Governor.hence": {"execute(uint256)"}}
# Calls written by hand, for methods that can succeed although the search of Lean finds no call. They run and are compared like
# its own ones, and an entry has to go as soon as the search finds a call. A report does not show them.
NAMED = {}
# Changes of a specification that the comparison has to notice, each with what differs then from the unchanged bytecode.
# Without an earlier version, these contracts also have to fail with half of the promised gas.
CHANGES = {
    "examples/fixed/Token.hence": [
        ("calls", "view totalSupply() = supply", "view totalSupply() = supply + 1"),
        ("events", "emit Approval(owner, spender, amount)", "emit Approval(spender, owner, amount)"),
        ("storage", "limit(owner, spender) = amount", "limit(spender, owner) = amount"),
        ("refuses", "limit(owner, spender) = amount", "require amount == 0\n    limit(owner, spender) = amount")],
    "tests/core/small/Till.hence": [
        ("ether", "send(to, amount)", "send(to, amount / 2)"),
        ("calls", "call token.balanceOf(self)", "call token.balanceOf(caller)"),
        ("calls", "{ view balanceOf", "{ balanceOf")],
    "tests/core/small/Opening.hence": [("calls", "shares.mint(caller, amount)", "shares.mint(self, amount)")],
    "tests/core/small/PurseV2.hence": [("storage", "total = old.total", "total = old.total + 1")]}
# Where Lean puts the contract. Here the sender and its nonce decide about that.
PLACE = 0xc0de00000000000000000001
MOST = 2**24
# More gas for altered code, so that its price does not hide what else is wrong with it.
SPARE = 10**7
# How many random instructions change in each contract, and how many with --long.
ALTERED, MANY = 6, 60
WORD = 2**256


def words(numbers):
    return b"".join((n % WORD).to_bytes(32, "big") for n in numbers)


def push(data):
    return bytes([0x5f + len(data)]) + data


def partner(answer, back, replies=(), later=None, width=4):
    """The code of a called contract. `back` is the input of its call back and the ether that it adds, or None.
    `replies` are selectors with an answer of their own. `later` are two selectors and what the second one answers after the
    first one was called. It answers with WIDTH equal words: in the search of Lean as many as the longest answer that the contract expects, and at least four."""
    differs = lambda selector: b"\x5f\x35\x60\xe0\x1c" + push(selector) + b"\x18"

    def reply(start):
        code = push(words([answer]))
        for selector, word in replies:
            # Compares the selector. If it is this one, its word takes the place of the other one.
            there = push((start + len(code) + 49).to_bytes(2, "big"))
            code += differs(selector) + there + b"\x57\x50" + push(words([word])) + b"\x5b"
        if later:
            first, selector, word = later
            there = push((start + len(code) + 20).to_bytes(2, "big"))
            code += differs(first) + there + b"\x57\x60\x01\x60\x01\x5d\x5b"
            there = push((start + len(code) + 54).to_bytes(2, "big"))
            code += differs(selector) + b"\x60\x01\x5c\x15\x17" + there + b"\x57\x50" + push(words([word])) + b"\x5b"
        # The word goes to memory WIDTH times: DUP1, PUSH offset, MSTORE.
        stores = [(b"\x5f" if i == 0 else push((32 * i).to_bytes(1 if i < 8 else 2, "big"))) + b"\x52" for i in range(width)]
        return code + b"\x80" + b"\x80".join(stores[:-1]) + stores[-1] + push((32 * width).to_bytes(1 if width < 8 else 2, "big")) + b"\x5f\xf3"
    if back is None:
        return reply(0)
    data, more = back
    store = b"".join(push(data[i:i + 32].ljust(32, b"\0")) + push(i.to_bytes(2, "big")) + b"\x52" for i in range(0, len(data), 32))
    pays = b"\x5f" if more is None else push(bytes([more])) + b"\x34\x01"
    ask = b"\x60\x01\x5f\x5d" + store + b"\x5f\x5f" + push(len(data).to_bytes(2, "big")) + b"\x5f" + pays + b"\x33\x5a\xf1"
    there = push((len(ask) + 13).to_bytes(2, "big"))
    return b"\x5f\x5c" + there + b"\x57" + ask + there + b"\x57\x5f\x5f\xfd\x5b" + reply(len(ask) + 14)


def calldata(data):
    return sum(16 if b else 4 for b in data)


def floor(node, data):
    """What this node charges at least for a transaction with this data. The pinned Anvil has no such price for Cancun."""
    return 21000 + 10 * sum(4 if b else 1 for b in data) if node.charges_floor else 0


class Chain:
    def __init__(self, node):
        self.node = node
        self.words = {}     # the storage of every contract by address and slot
        self.hidden, self.seen = set(), set()       # libraries, and the contracts whose code is known

    def send(self, *call):
        """The receipt of a transaction, or None if it fails."""
        receipt = self.receipt(*call)
        return receipt if int(receipt["status"], 16) else None

    def receipt(self, sender, to, data, value, time, gas):
        self.node.many([("anvil_impersonateAccount", chain.address(sender)), ("anvil_setBalance", chain.address(sender), hex(RICH))])
        self.node.rpc("evm_setNextBlockTimestamp", hex(time))
        tx = {"from": chain.address(sender), "data": "0x" + data.hex(), "value": hex(value), "gas": hex(gas), "gasPrice": "0x0"}
        return self.node.receipt(self.node.rpc("eth_sendTransaction", tx | ({} if to is None else {"to": chain.address(to)})))

    def exact(self, sender, to, data, value, time, bound):
        """The receipt of a call that gets BOUND, which includes the price of the transaction, and what the called contracts used.
        And what is wrong if it cannot succeed with that."""
        before = self.node.rpc("evm_snapshot")
        receipt = self.receipt(sender, to, data, value, time, MOST)
        if not int(receipt["status"], 16):
            return receipt, "fails"
        most, least = bound + self.foreign(receipt), floor(self.node, data)
        if most < least:
            # The chain takes no transaction with so little gas. What the code used stands only in its single steps.
            self.node.floored += 1
            used = 21000 + calldata(data) + self.spent(receipt)
            return receipt, used > most and f"uses {used}, but {most} was promised"
        self.node.revert(before)
        receipt = self.receipt(sender, to, data, value, time, most)
        return receipt, not int(receipt["status"], 16) and f"fails with the promised gas {most}"

    def spent(self, receipt):
        """What the code of a transaction used."""
        steps = self.node.rpc("debug_traceTransaction", receipt["transactionHash"], {"disableStorage": True, "disableStack": True})["structLogs"]
        steps = [x for x in steps if x["depth"] == 1]
        return steps[0]["gas"] - steps[-1]["gas"] + steps[-1]["gasCost"] if steps else 0

    def trace(self, receipt, tracer, **config):
        return self.node.rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": tracer, "tracerConfig": config})

    def foreign(self, receipt):
        """The gas of the contracts that ours called or created, what they called included."""
        return sum(int(x["gasUsed"], 16) for x in self.trace(receipt, "callTracer").get("calls", ()) if int(x["to"], 16) not in self.hidden)

    def answer(self, receipt):
        return bytes.fromhex(self.trace(receipt, "callTracer").get("output", "0x")[2:])

    def refused(self, receipt):
        """Whether a contract failed that ours had called."""
        return any("error" in x for x in self.trace(receipt, "callTracer").get("calls", ()))

    def frames(self, receipt):
        """All calls and creations of a transaction in their order, as in Expected.frames."""
        out, todo = [], [self.trace(receipt, "callTracer")]
        while todo:
            x = todo.pop()
            todo += reversed(x.get("calls", ()))
            made = x["type"].startswith("CREATE")
            data = [b"" if made else bytes.fromhex(x.get(k, "0x")[2:]) for k in ("input", "output")]
            # The code of an upgraded contract runs at another address. Only the outer one is a call.
            if x["type"] != "DELEGATECALL" and not (made is False and int(x["to"], 16) in self.hidden):
                out.append(("create" if made else "view" if x["type"] == "STATICCALL" else "call", *(int(x[k], 16) for k in ("from", "to")), int(x.get("value", "0x0"), 16), *data))
        return out

    def storage(self, receipt):
        """Follow what the transaction changed. Only words that are not zero stay."""
        change = self.trace(receipt, "prestateTracer", diffMode=True)
        for when in "pre", "post":
            for a, x in change[when].items():
                for slot, v in x.get("storage", {}).items():
                    self.words.setdefault(int(a, 16), {})[int(slot, 16)] = int(v, 16) if when == "post" else 0
        self.words = {a: left for a, x in self.words.items() if (left := {k: v for k, v in x.items() if v})}

    def differences(self, receipt, said):
        """What a client sees after a transaction and the specification does not say."""
        logs = [(int(x["address"], 16), tuple(int(t, 16) for t in x["topics"]), bytes.fromhex(x["data"][2:])) for x in receipt["logs"]]
        people = sorted(said.ether)
        ether = self.node.many([("eth_getBalance", chain.address(a), "latest") for a in people])
        storage = {a: said.storage(a) for a, c in said.at.items() if isinstance(c, Contract)}
        rows = [("calls", self.frames(receipt), said.frames), ("events", logs, said.events()),
                ("ether", {a: int(x, 16) for a, x in zip(people, ether)}, said.ether),
                ("storage", self.words, {a: x for a, x in storage.items() if x})]
        return [f"{what} {shown(got)}, but the specification says {shown(want)}" for what, got, want in rows if got != want]


def shown(x):
    """Numbers as a reader of a trace knows them."""
    if isinstance(x, dict):
        return "{" + ", ".join(f"{shown(k)}: {shown(v)}" for k, v in sorted(x.items())) + "}"
    if isinstance(x, (list, tuple)):
        return "[" + ", ".join(map(shown, x)) + "]"
    return x.hex() or "-" if isinstance(x, bytes) else hex(x) if isinstance(x, int) else x


def declared(hints, abi):
    """The methods of a package with their selectors, inputs and gas bounds, and the constructor."""
    entries = {f["name"]: f["inputs"] for f in abi if f["type"] == "function"}
    first = next((f["inputs"] for f in abi if f["type"] == "constructor"), [])
    # The method that replaces the code is not in the ABI of every version.
    unknown = [{"type": "address"}]
    plain = {"receive()": dict(selector="0x", gas=hints["receive"]["gas"]["max"], inputs=[], entry=hints["receive"].get("entry"))} if "receive" in hints else {}
    return {m["signature"]: dict(selector=m["selector"], gas=m["gas"]["max"], inputs=entries.get(m["name"], unknown), entry=m["entry"])
            for m in hints["methods"]} | plain | {"constructor": dict(selector="0x", inputs=first)}


@dataclass(frozen=True)
class Version:
    """What a package says about one version of a contract: its code, its methods with their bounds, and its specification,
    which also has the families of the hints."""
    creation: bytes
    runtime: bytes
    methods: dict
    spec: dict
    abi: list

    def inputs(self, call, name, me):
        """The arguments of an example, encoded and as the specification counts them."""
        row = self.methods[name]
        data = encoded(row["inputs"], [me if n == PLACE else n for n in call["arguments"]])
        method = self.spec["constructor"] if name == "constructor" else self.spec["receive"] if name == "receive()" else \
            next((m for m in self.spec["methods"] if m["signature"] == name), None)
        return bytes.fromhex(row["selector"][2:]) + data, method and decoded(method["inputs"], data)


def replay(node, report, first, second=None, parts=()):
    """Every example of a report on a new chain, with exactly the gas that the report promises, and in the interpreter of
    specifications. How many calls ran, what went wrong, and how many values of the state only the chain could tell.
    The examples begin with the FIRST version if there is a SECOND one. PARTS are also the created contracts."""
    wrong, ran, taken = [], 0, 0
    plans, images = {p.spec["name"]: p.spec for p in parts}, {p.spec["name"]: p.runtime for p in parts}
    upgrade = report["upgrade"]
    name_of = lambda name: "receive" if name == "receive()" else name

    def install(places, code):
        if places:
            node.many([("anvil_setCode", chain.address(a), "0x" + code.hex()) for a in places])

    # A contract without methods is only created.
    alone = [{"signature": "constructor", "example": {"creation": None, "after": [], "inside": True}}]
    for row in report["methods"] or alone:
        goal, x = row["signature"], row["example"]
        if x is None:
            continue
        start, client, version = node.rpc("evm_snapshot"), Chain(node), first
        made = x["creation"] or (upgrade["example"] | {"sender": upgrade["example"]["creator"]} if upgrade else report["example"])
        data, args = first.inputs(made, "constructor", None)
        init = first.creation + data
        base = 53000 + calldata(init) + 2 * ((len(init) + 31) // 32)
        # The bound for the first version is in its own report.
        gas = MOST if upgrade else max(floor(node, init), base + report["constructor"]["gas"])
        receipt = client.send(made["sender"], None, init, made["value"], made["time"], gas)
        said, name = None, "constructor"

        def compare(receipt, run):
            """Whether the specification allows the transaction and says the same about it."""
            nonlocal taken
            client.storage(receipt)
            said.solution, before = Solution(said, client.words), said.taken
            try:
                run()
            except (Revert, Stuck) as e:
                wrong.append(f"{goal}: {name} succeeds, but the specification refuses it: {e}")
                return False
            taken += said.taken - before
            found = client.differences(receipt, said)
            # What stands at the address of every contract. An upgrade leaves the first version there.
            codes = {a: standing(c, first.runtime if a == me else images[c.spec["name"]]) for a, c in said.at.items() if isinstance(c, Contract)}
            there = node.many([("eth_getCode", chain.address(a), "latest") for a in codes])
            found += [f"code of {a:#x} is another one" for (a, code), x in zip(codes.items(), there) if x != "0x" + code.hex()]
            wrong.extend(f"{goal}: {name}: {what}" for what in found)
            return not found
        if receipt is None:
            wrong.append(f"{goal}: the creation fails with its bound of {report['constructor']['gas']}")
        else:
            me = int(receipt["contractAddress"], 16)
            said = Expected(me, plans)
            said.time = made["time"]
            good = compare(receipt, lambda: said.create(first.spec, made["sender"], args, made["value"]))
            for name, call in [(y["method"], y) for y in x["after"]] + [(goal, x)] * (not x["inside"]):
                if not good:
                    break       # everything after a difference may differ too
                ran += 1
                data, args = version.inputs(call, name, me)
                partners, others = {}, []
                moves = upgrade and version is first and name == upgrade["method"]
                if moves:
                    install(call["arguments"], second.runtime)
                if call["others"]:
                    back, answer = call["others"]["callsBack"], call["others"]["answer"]
                    mine = lambda n: me if n == PLACE else n
                    replies = [(keccak(r["method"].encode())[:4], mine(r["answer"])) for r in call["others"]["replies"]]
                    later = (r := call["others"]["later"]) and (*(keccak(r[k].encode())[:4] for k in ("after", "method")), r["answer"])
                    others, width = call["others"]["at"], call["others"].get("width", 4)
                    more = back and back["pays"]
                    asked = back and version.inputs(back, back["method"], me)
                    install(others, partner(mine(answer), back and (asked[0], more), replies, later, width))
                    if more:        # what it adds to the ether that it got
                        node.many([("anvil_setBalance", chain.address(n), hex(RICH)) for n in others])
                    partners = {a: Partner(mine(answer), back and (name_of(back["method"]), asked[1], more),
                                           [(int.from_bytes(k, "big"), n) for k, n in replies],
                                           later and (*(int.from_bytes(k, "big") for k in later[:2]), later[2]), width) for a in others}
                bound = 21000 + calldata(data) + (upgrade["gas"] if moves else version.methods[name]["gas"])
                receipt, fault = client.exact(call["sender"], me, data, call["value"], call["time"], bound)
                if fault:
                    wrong.append(f"{goal}: {name} {fault}")
                    break
                said.time = call["time"]
                if moves:
                    good = compare(receipt, lambda: said.replace(call["sender"], second.spec, call["arguments"][0], data))
                    version = second
                else:
                    good = compare(receipt, lambda: said.transact(call["sender"], name_of(name), args, call["value"], partners))
                install(others, b"")
        node.revert(start)
    return ran, wrong, taken


def searched(source, others, packing=False):
    """The report of a contract that is only compiled, as far as the replay needs it, and its versions. The search is the
    one of the certificate, and so is the bound of the creation. The other bounds are the ones that the certificate proves.
    None if fields should share a slot and none does."""
    parts = core_tries.family(source, others, packing)
    if packing and not any(p.get("shift") for part in parts for p in part.hints["places"].values()):
        return None
    found = core_tries.search(parts)
    if found is None:
        raise SystemExit(f"{source.stem}: no successful creation")
    rows, _, _, need, example = found
    report = {"upgrade": None, "example": example, "constructor": {"gas": need},
              "methods": [{"signature": name, "example": call} for name, call in rows.items()]}
    return report, [version(path, part.creation, part.runtime, part.hints) for path, part in zip((source, *others), parts)]


def version(path, creation, runtime, hints):
    abi = core.abi(json.loads(core_tries.exported(path))["host"])
    return Version(creation, runtime, declared(hints, abi), placed(specified(path), hints), abi)


def placed(spec, hints):
    """A specification with the places of its fields, which only the hints know."""
    there = {f["name"] for where in ("families", "transient") for d in hints[where] for f in d["fields"]}
    there |= {name for name, p in hints["places"].items() if "code" in p}
    # A field without a place shows only in what the methods return. An invariant has to say what it is.
    gone = {t["name"] for t in spec["tables"] if t["value"][0] != "text"} - there
    if unknown := gone - {name for name, *_ in computed.candidates(spec, {})}:
        raise SystemExit(f"{spec['name']} has no slot for {', '.join(sorted(unknown))}, and no invariant determines it")
    return spec | {"families": hints["families"], "gone": gone, "hints": hints}


def specified(path):
    """The specification of a version, with who may replace it and what its own upgrade does."""
    said = json.loads(core_tries.exported(path))
    return said["spec"] | {"upgradeable": said["upgradeable"], "upgrade": said["upgrade"]}


def certified(source, options):
    """The report of a verified package and its versions."""
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="examples-") as tmp:
        linked, report = core_small.build(source, Path(tmp), 1200, options, callees)
        if report["status"] != "verified":
            raise SystemExit(f"{source.stem} is rejected: {report['reason']}\n{json.dumps(report)[:2000]}")
        image = lambda path, name: bytes.fromhex((linked[path] / f"{name}.hex").read_text().strip().removeprefix("0x"))
        parts = [version(path, image(path, "creation"), image(path, "runtime"), json.loads((linked[path] / "hints.json").read_text()))
                 for path in (source, *(p for p in linked if p != source))]
    for m in report["methods"]:
        # The report states the bounds. The hints only propose them.
        if parts[0].methods[m["signature"]]["gas"] != m["gas"]:
            raise SystemExit(f"{source.stem}: the report has another bound for {m['signature']} than the hints")
        if report["upgrade"]:
            parts[0].methods[m["signature"]]["gas"] = m["gasAfterUpgrade"]
    return report, parts


def sources():
    """Every contract that verifies, and those that the engine had not seen, whether it can prove them or not. A file of interfaces has none."""
    small = [p for p, (mark, _) in core_small.sources().items() if mark == "VERIFIED"]
    found = dict.fromkeys([*CORPUS, *small, *sorted((ROOT / "examples/core").rglob("*.hence")),
                           *sorted((ROOT / "tests/core/unseen").rglob("*.hence"))])
    # The long ones first, so that no job waits for them at the end.
    return sorted((p for p in found if str(p.relative_to(ROOT)) not in LEFT_OUT and re.search(r"^(contract|library)\b", p.read_text(), re.M)), key=lambda p: -p.stat().st_size)


def callees(source):
    """The sources of the contracts that this one creates, replaces or calls as certified."""
    cases = [c for m in json.loads((ROOT / "tests/core/milestones.json").read_text())["milestones"] for c in m["cases"]]
    named = {ROOT / c["source"]: [ROOT / p for p in c.get("callees", {}).values()] for c in cases}
    found, todo = [], [source]
    while todo:
        path = todo.pop(0)
        for p in (*core_small.children(path), *named.get(path, ())):
            if p not in found:
                found.append(p)
                todo.append(p)
    return found


def changed(source, part):
    """The version PART of a source with every one of its CHANGES in the specification, and what each has to break."""
    for kind, old, new in CHANGES.get(os.path.relpath(source, ROOT), ()):
        text = source.read_text()
        if text.count(old) != 1:
            raise SystemExit(f"{source.stem} does not have {old!r} once")
        with TemporaryDirectory(prefix="examples-") as tmp:
            for path in core_small.children(source):
                (Path(tmp) / path.name).write_text(path.read_text())
            other = Path(tmp) / source.name
            other.write_text(text.replace(old, new))
            spec = specified(other)
        yield kind, new, replace(part, spec=spec | {k: part.spec[k] for k in ("families", "gone", "hints")})


@dataclass
class Result:
    """What one contract or world showed. TAKEN counts the values of the state that only the chain could tell, MISSED are methods
    without an example, ALTERED counts the images with a mistake that were noticed, and UNSEEN the mistakes that no example
    shows. ENDLESS are changes with which the interpreter does not finish, so nobody knows whether they are mistakes. REFUSED are calls that had to fail, INSIDE those of them where a called contract did, and FLOORED those where the
    chain charged the calldata instead of the code."""
    calls: int = 0
    wrong: list = field(default_factory=list)
    taken: int = 0
    missed: list = field(default_factory=list)
    altered: int = 0
    unseen: int = 0
    endless: int = 0
    refused: int = 0
    inside: int = 0
    floored: int = 0
    shared: int = 0         # 1 if the layout with shared slots was played too
    seconds: float = 0


def one(item, prove, count, store):
    """The result of a source or of a world, which is only a name. A failure becomes a text, since not every exception can leave
    its process."""
    start, core_tries.STORE = time.monotonic(), store
    try:
        if isinstance(item, Path):
            result = play(item, prove, count)
        else:
            import core_worlds      # which uses this file
            result = core_worlds.world(item)
    except (Exception, SystemExit) as e:
        result = Result(wrong=[f"{type(e).__name__}: {e}"])
    result.seconds = time.monotonic() - start
    return result


def serve(pipe, work, *rest):
    """One worker: a result for every item that comes through the pipe, until None comes."""
    core.tactics("compiled")
    while (item := pipe.recv()) is not None:
        pipe.send(work(item, *rest))


def spread(jobs, items, work, *rest):
    """Each item with its result, from several processes. If one of them dies, for example since the memory is full, nothing new
    begins, the others finish what they have, and the error names what the dead one did and what nobody has begun. The
    compiler is written in Python, so threads would wait for each other."""
    todo, busy, dead = list(items), {}, []
    for _ in range(min(jobs, len(todo))):
        here, there = Pipe()
        process = Process(target=serve, args=(there, work, *rest), daemon=True)
        process.start()
        there.close()       # so that the end of the process ends the pipe
        busy[here] = process, todo.pop(0)
        here.send(busy[here][1])
    while busy:
        for pipe in wait(list(busy)):
            process, item = busy.pop(pipe)
            try:
                result = pipe.recv()
            except EOFError:
                process.join()
                dead.append(f"{item} (exit code {process.exitcode})")
                continue
            yield item, result
            if todo and not dead:
                busy[pipe] = process, todo.pop(0)
                pipe.send(busy[pipe][1])
            else:
                pipe.send(None)
                process.join()
    if dead:
        raise SystemExit(f"A worker died at {', '.join(dead)}. Not begun: {', '.join(map(str, todo)) or 'nothing'}")


def play(source, prove, count):
    """Play one contract, and then the controls: altered images of it, and changes of its specification."""
    mark = re.match(core_small.MARKS, source.read_text())
    options = mark[3].split() if mark and mark[3] else ()
    others = callees(source)
    replaces = re.search(r"\bupgrade from \w+", source.read_text())
    if prove or replaces:
        return judged(source, mark, *certified(source, options), count)
    result = judged(source, mark, *searched(source, others), count)
    # The driver keeps this layout wherever its proof succeeds, so its code runs as well.
    if not result.wrong and (shared := searched(source, others, True)):
        more = judged(source, mark, *shared, count)
        for name in "calls", "taken", "altered", "unseen", "endless", "refused", "inside", "floored":
            setattr(result, name, getattr(result, name) + getattr(more, name))
        result.wrong, result.shared = [f"where fields share a slot: {x}" for x in more.wrong], 1
    return result


def judged(source, mark, report, parts, count):
    """What the examples of this report show about the images in PARTS."""
    first, second = (next(p for p in parts if p.spec["name"] == report["upgrade"]["from"]), parts[0]) if report["upgrade"] else (parts[0], None)
    named, spare = NAMED.get(os.path.relpath(source, ROOT), {}), []
    for m in report["methods"]:
        if m["signature"] in named:
            spare += [f"the search finds a call of {m['signature']} itself, so the one in NAMED can go"] if m["example"] else []
            m["example"] = m["example"] or named[m["signature"]]
    with chain.anvil() as node:
        ran, wrong, taken = replay(node, report, first, second, parts)
        wrong += spare
        altered, blind, unseen, endless = (0, [], 0, 0) if wrong else noticed(node, report, first, second, parts, count)
        wrong += blind
        for kind, text, part in changed(source, second or first):
            _, found, _ = replay(node, report, *((first, part) if second else (part,)), parts=parts)
            if not any(f": {kind} " in x or f" {kind} it" in x for x in found):
                wrong.append(f"no difference in the {kind} from a specification with {text!r}: {found}")
        if os.path.relpath(source, ROOT) in CHANGES and not second:
            small = {name: m | {"gas": m["gas"] // 2} for name, m in first.methods.items() if name != "constructor"}
            _, found, _ = replay(node, report, replace(first, methods=first.methods | small), parts=parts)
            if not any("fails with the promised gas" in x for x in found):
                wrong.append(f"half of the promised gas is enough: {found}")
    if not ran and report["methods"]:
        wrong.append("no example of a call")
    if not altered and not wrong:
        wrong.append("no altered image shows that the comparison notices a mistake")
    gates = {p.spec["upgradeable"]["method"] for p in parts if p.spec["upgradeable"]}     # these run in the examples of the second version
    missed = [m["signature"] for m in report["methods"] if m["example"] is None and m["signature"] not in gates]
    known = set(mark[4].split(", ")) if mark and mark[4] else UNCALLED.get(os.path.relpath(source, ROOT), set())
    if set(missed) != known:
        wrong.append(f"no example of {', '.join(missed) or 'none'}, expected of {', '.join(sorted(known)) or 'none'}")
    return Result(ran, wrong, taken, missed, altered, unseen, endless, floored=node.floored)


def noticed(node, report, first, second, parts, count=ALTERED):
    """How many altered images the comparison notices, those that it does not, and how many changes no example shows."""
    changes, unseen, endless = core_altered.Altered(report, first, second).changes(count)
    easy = lambda part: {name: m if name == "constructor" else m | {"gas": m["gas"] + SPARE} for name, m in part.methods.items()}
    report = report | {"constructor": {"gas": report["constructor"]["gas"] + SPARE}}
    if second:
        report["upgrade"] = report["upgrade"] | {"gas": SPARE}
    blind = []
    for change in changes:
        images = dict(runtime=change.runtime, methods=easy(second or first)) | ({} if second else {"creation": change.creation})
        versions = (first, replace(second, **images)) if second else (replace(first, **images),)
        row = [m for m in report["methods"] if m["signature"] == change.goal]
        # A changed constructor has to install the right code.
        if not replay(node, report | {"methods": row}, *versions, parts=parts)[1]:
            blind.append(f"nobody notices the example of {change.goal} with {change.text}")
    return len(changes) - len(blind), blind, unseen, endless


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("sources", nargs="*", metavar="SOURCE", help="a file, or the name of a world in untrusted/core_worlds.py")
    ap.add_argument("--long", action="store_true", help=f"{MANY} random changes of each contract instead of {ALTERED}, and more worlds")
    ap.add_argument("--prove", action="store_true", help="take the examples of the certificate, which takes much longer")
    ap.add_argument("--jobs", type=int, default=3)
    args = ap.parse_args()
    if args.jobs > 1:
        threads = int(os.environ.get("LEAN_NUM_THREADS") or os.cpu_count())
        os.environ["LEAN_NUM_THREADS"] = str(max(2, threads // args.jobs))
    import core_worlds
    worlds, done = [*core_worlds.WORLDS, *(core_worlds.LONG if args.long else ())], []
    named = [x if x in core_worlds.WORLDS | core_worlds.LONG else Path(x).resolve() for x in args.sources]
    # The worlds come last, when their contracts have been compiled.
    with TemporaryDirectory(prefix="examples-") as store:
        for item, r in spread(args.jobs, named or [*sources(), *worlds], one, args.prove, MANY if args.long else ALTERED, store):
            done.append(r)
            refused = f"{r.refused} refused calls, {r.inside} of them inside, " if r.refused else ""
            note = f", no example of {', '.join(r.missed)}" if r.missed else ""
            print(f"{item.stem if isinstance(item, Path) else item}: {r.calls} calls, {refused}{r.altered} altered images noticed, {r.seconds:.0f} s{note}",
                  *(w[:1500] for w in r.wrong), sep="\n  ", flush=True)
    count = lambda name: sum(getattr(r, name) for r in done)
    bad = sum(len(r.wrong) for r in done)
    print(f"{len(done)} contracts and worlds, {count('calls')} calls with the promised gas, {count('refused')} refused, {bad} wrong; "
          f"{count('altered')} altered images noticed, and {count('unseen')} changes that alter no example"
          + f"; {count('shared')} contracts also with fields that share a slot"
          + (f"; {n} changes are not judged, because the interpreter does not finish with them" if (n := count("endless")) else "")
          + (f"; {n} values of the state are those of the chain, judged by the rules" if (n := count("taken")) else "")
          + (f"; this Anvil charges the calldata price of Prague, for {n} calls more than was promised, so there the single steps were counted"
             if (n := count("floored")) else ""))
    return bool(bad)


if __name__ == "__main__":
    raise SystemExit(main())
