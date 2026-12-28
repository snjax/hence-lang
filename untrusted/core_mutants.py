#!/usr/bin/env python3
"""Change one instruction of a verified contract and see whether the certificate notices.

  core_mutants.py SOURCE [--callee SOURCE]... [--count N] [--seed S] [--jobs J] [--loops | --joins | --creation] [--library PART] [--calls C] [--clock N] [--only METHOD [--effort E] [--paths KINDS] [--supported]] [--seconds S]

Every mutant keeps the hints of the original, so only the bytes are wrong. The
checker has to reject a mutant or prove it. A proved mutant is run next to the
original on random call sequences by the interpreter below, which shares no code
with the engine. A different answer, storage, event or call is a hole in the checker,
and the exit code is 1. With --loops only instructions inside of loops change. With
--joins only those just before and behind a place where paths go on as one. Then the
hints lie too: the checker also gets each mutant without the law of the joins and
without the joins, and none of these may hide what the change does. With --creation the code changes that runs
once and installs the contract. Then random creations are compared, also with malformed arguments.

With --clock the certificate speaks only of block times below 2^N, and so do the calls. Some come close to this limit.

With --library the shared mathematics of SOURCE stands in a contract of its own, as with `hence build --library`. With
`--library asks` the code of the contract changes and with `--library answers` that of its library. The calls between the
two are not compared, because no specification mentions them.

With --only a mutant is checked in one method, and there on the paths that the original does not have. This is for a
contract whose whole proof takes too long to repeat. The script does not prove the original, so SOURCE has to be one that
verifies. Only instructions that calls of the method have reached change, and only these calls are compared. The first mutant
that is rejected without numbers gives a control: all paths of the original that are checked have to pass the same check. The
last line repeats its result. If the original is open too, a rejection without numbers says nothing.
There is no report, so the examples come from core_tries.py. Partners play the certified callees, as in the examples. They may
do what a certified callee never does, so look at such a difference before you call it a hole.
Here "equal" speaks about this one method. A partner can call back another one, and a change there is not checked: name that
method with --only to see it rejected.
If the proof of the method is long or not complete yet, give each path less with --effort. A path of the original that needs
more is then open as well, and the control says so. Take the smallest effort with which the original passes. "false for some numbers" needs no control: there the engine has found numbers
for which the condition of the mutant is false.
If the loops of the method have no proof yet, `--paths success,revert` checks only the paths that end the method. It changes
instructions that such a call comes to after its last loop. Other KINDS are parts of the names of paths in a rejection, for example
`round of the loop at pc 8338`. A mutant is `not checked` if none of the chosen paths is different, so it says nothing. A proved
mutant that differs is marked LOOK and not HOLE: the difference can come from a path of another kind. Check that kind for it.
Without a difference it is only `equal so far`. The calls seldom have very large numbers or a rare state, so check the other
kinds here too.
A rejection says little if the engine only cannot follow the changed code. With --supported the changes are other numbers and
other words in a computation, and a mutant counts only if the engine follows it and a chosen path is different. The last line
says how many others were skipped, and why.

The constructor writes some fields into the code. Each sequence runs the code that its own creation installs, and a mutant gets
the same values at these places. A change of such a place would change nothing, so there is none.

Half of the sequences start with the calls that the report names as an example of
some method. All go on with random calls and with some like those that succeeded. Each example has to succeed here too.
Other contracts are played by partners that answer with one word, fail, say
nothing or call back once. Contracts that SOURCE creates or calls as certified
run their own code. Name the source of each with --callee. A rejected mutant that no call tells from the
original is no error: it may cost more gas, or the calls miss it. A check that takes too long has no answer: a changed
loop of a constructor may never end, and the checker follows it round by round.
Without --only the exit code is 1 as well if the run says too little: more than a quarter of the mutants have no answer,
one was rejected before the checker came to its code, or of ten and more fewer than two fifths were proved or rejected
for what the changed code does. The last line counts the reasons.
The first line says how many calls of each method succeeded, so it shows what they miss.
"""
import argparse
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor, as_completed
import copy
from contextlib import nullcontext
from dataclasses import replace
from functools import lru_cache
import json
from pathlib import Path
import random
import re
import sys
from tempfile import TemporaryDirectory
from threading import Lock, local
from time import monotonic
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
import core_tries
from backend.core.evm import NAMES, OPS, disassemble, keccak

WORD = 2**256
# The examples of Lean put the contract at this address too.
ME, PEOPLE = 0xC0DE00000000000000000001, (0xA11CE, 0xB0B)
PARTNERS = {0x57000001: "word", 0x57000002: "word", 0x57000003: "fails", 0x57000004: "silent", 0x57000005: "back", 0x57000006: "insists"}
# What the called contracts do: all the same if there is a kind and otherwise as the table says, the word
# that they answer with, and the input of the call back. It pays the ether that they got and `more`.
# `replies` are pairs of a selector and the word with which it is answered instead. `main` is the code of the contract,
# for a callee that asks it something. `later` are two selectors and the word that the second one answers after the first was called.
# An answer is the word `width` times.
Play = namedtuple("Play", "kind word back more replies main later width", defaults=(None, 1, b"", None, (), b"", None, 4))
GAS = 10**7
# The balance of the contract and the number of its creations stand next to its storage. The slots of
# another contract with real code are pairs of its address and the slot, and its code is there too.
ETHER, BORN, CODE = -1, -2, -3
# Where the certified callees live, and the library.
PEERS, LIBRARY = 0x7E000000, 0x71B000000
STEPS = 200_000
# Where a code and a set stand here, the set collects the places that the contract itself comes to in this code.
REACHED = None
ENDS = {"success": "returned", "revert": "reverted"}
# Instructions that take and give the same number of words. Any of them can stand for any other.
GROUPS = [("add", "sub", "mul", "div", "mod", "lt", "gt", "slt", "sgt", "eq", "and", "or", "xor", "shl", "shr", "byte", "keccak"),
          ("iszero", "not", "sload", "tload", "mload", "calldataload"), ("addmod", "mulmod"), ("mstore", "sstore", "tstore", "return", "revert"),
          ("caller", "callvalue", "calldatasize", "timestamp", "self", "gas")]


class Fault(Exception):
    pass


class Unfinished(Exception):
    """More work than STEPS instructions, where long memory counts more. How the call ends is not known, so no frame may go
    on after it."""


def execute(code, storage, data, caller, value, time=1, play=Play(), me=ME):
    """The outcome of one call: status, answer, events and storage. Gas is not counted. The calls to
    others are events too, together with what a call back has seen. The status is unfinished after the work of STEPS instructions."""
    storage, transient, events = dict(storage), {}, []
    if me == ME:
        play = play._replace(main=code)
    try:
        status, out = enter(code, (storage, transient, events), data, caller, value, time, play, me=me)
    except Unfinished:
        return "unfinished", b"", [], None
    if left := {k: v for k, v in transient.items() if v}:
        # The next call of the same transaction would find this, for example a lock that is still closed.
        events.append(("left", left))
    return status, out, *((events, storage) if status == "returned" else ([], None))


def seat(me, slot):
    return slot if me == ME else (me, slot)


def enter(code, world, data, caller, value, *rest, me=ME):
    """Run one frame on the storage, the transient storage and the events, which a failure restores."""
    before = [copy.copy(x) for x in world]
    world[0][seat(me, ETHER)] = world[0].get(seat(me, ETHER), 0) + value
    status, out = frame(code, *world, data, caller, value, *rest, me=me)
    if status != "returned":
        for x, old in zip(world, before):
            x.clear()
            x.extend(old) if isinstance(x, list) else x.update(old)
    return status, out


@lru_cache(64)
def jumps(code):
    return {pc for pc, name, _ in disassemble(code) if name == "jumpdest"}


def frame(code, storage, transient, events, data, caller, value, time=1, play=Play(), static=False, depth=0, me=ME):
    targets = jumps(code)
    reached, heads = REACHED[1:] if REACHED is not None and me == ME and code == REACHED[0] else (None, ())
    stack, memory, pc, answer, left = [], bytearray(), 0, b"", STEPS

    def reach(start, size):
        if size:
            # No transaction can pay for so much, but one can pay for a quarter of it, and then a change only costs gas.
            if start + size > 2**22:
                raise Fault("memory")
            memory.extend(bytes(max(0, (start + size + 31) // 32 * 32 - len(memory))))

    def read(start, size):
        nonlocal left
        left -= size >> 6
        reach(start, size)
        return bytes(memory[start:start + size])

    def store(start, value):
        nonlocal left
        left -= len(value) >> 6
        reach(start, len(value))
        memory[start:start + len(value)] = value

    def call(gas, to, value, data, quiet):
        """Whether the partner succeeds, and its answer."""
        to %= 2**160
        if static and value:
            raise Fault("ether from a static call")
        if not (to == LIBRARY and quiet):
            events.append(("call", quiet, gas, to, value, data))
        kind = play.kind or PARTNERS.get(to)
        if storage[seat(me, ETHER)] < value or depth > 20:
            return False, b""
        if to in (me, ME) or (to, CODE) in storage:
            storage[seat(me, ETHER)] -= value
            status, out = enter(storage.get((to, CODE), code if to == me else play.main), (storage, transient, events), data, me, value, time, play, quiet, depth + 1, me=to)
            storage[seat(me, ETHER)] += value * (status != "returned")
            return status == "returned", out
        if kind == "fails":
            return False, b"\x01\x02\x03\x04"
        storage[seat(me, ETHER)] -= value
        if kind in ("back", "insists") and depth == 0 and me == ME:
            paid = 0 if play.more is None else value + play.more
            events.append(("back", *enter(code, (storage, transient, events), play.back, to, paid, time, play, quiet, 1)))
            if kind == "insists" and events[-1][1] != "returned":
                storage[ETHER] += value
                return False, b""
        if kind not in ("word", "back", "insists"):
            return True, b""
        word = dict(play.replies).get(data[:4], play.word)
        if play.later:
            first, second, other = play.later
            if data[:4] == first:
                transient[to, 1] = 1
            if data[:4] == second and transient.get((to, 1)):
                word = other
        return True, word.to_bytes(32, "big") * play.width

    def create(value, init):
        """The address of a new contract, or zero, and the answer."""
        if static:
            raise Fault("a creation in a static call")
        events.append(("create", value, init))
        if storage[seat(me, ETHER)] < value or depth > 20:
            return 0, b""
        born = storage.get(seat(me, BORN), 0)
        storage[seat(me, BORN)] = born + 1
        # Any function of these two will do, since the theorem does not name the address.
        place = int.from_bytes(keccak(me.to_bytes(32, "big") + born.to_bytes(32, "big"))[12:], "big")
        storage[seat(me, ETHER)] -= value
        status, out = enter(init, (storage, transient, events), b"", me, value, time, play, False, depth + 1, me=place)
        if status == "returned":
            storage[place, CODE] = out
            return place, b""
        storage[seat(me, ETHER)] += value
        return 0, out

    def hand(to, data):
        """Run the code of another version for this account, with the same caller and ether."""
        other = storage.get((to, CODE), b"")
        if other == code:
            raise Fault("the code hands the call to itself")
        storage[seat(me, ETHER)] -= value
        status, out = enter(other, (storage, transient, events), data, caller, value, time, play, static, depth, me=me)
        storage[seat(me, ETHER)] += value * (status != "returned")
        return status == "returned", out

    signed = lambda x: x - WORD if x >> 255 else x
    binary = {
        "add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "div": lambda a, b: a // b if b else 0,
        "mod": lambda a, b: a % b if b else 0, "lt": lambda a, b: a < b, "gt": lambda a, b: a > b, "eq": lambda a, b: a == b,
        "slt": lambda a, b: signed(a) < signed(b), "sgt": lambda a, b: signed(a) > signed(b), "and": lambda a, b: a & b,
        "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b, "shl": lambda a, b: b << a if a < 256 else 0,
        "shr": lambda a, b: b >> a if a < 256 else 0, "byte": lambda a, b: b >> 8 * (31 - a) & 255 if a < 32 else 0}
    plain = {"caller": caller, "callvalue": value, "calldatasize": len(data), "timestamp": time, "self": me, "codesize": len(code),
             "gas": GAS}
    try:
        while left > 0:
            left -= 1
            name = NAMES.get(code[pc], "invalid") if pc < len(code) else "stop"
            here, pc = pc, pc + 1
            if reached is not None:
                if here in heads and not depth:
                    reached.clear()
                reached.add(here)
            if name.startswith("push"):
                size = int(name[4:])
                stack.append(int.from_bytes(code[pc:pc + size].ljust(size, b"\0"), "big"))
                pc += size
            elif name.startswith("dup"):
                stack.append(stack[-int(name[3:])])
            elif name.startswith("swap"):
                n = int(name[4:]) + 1
                stack[-1], stack[-n] = stack[-n], stack[-1]
            elif pc <= len(code) and code[here] == 0xf4:
                # DELEGATECALL, which only the prologue of a contract with several versions has.
                _, to, start, size, out, most = [stack.pop() for _ in range(6)]
                good, answer = hand(to % 2**160, read(start, size))
                reach(out, most)
                store(out, answer[:most])
                stack.append(int(good))
            elif name not in OPS:
                raise Fault(name)
            else:
                needs = OPS[name][1]
                if len(stack) < needs:
                    raise Fault("stack")
                a = [stack.pop() for _ in range(needs)]
                if name in binary:
                    stack.append(int(binary[name](*a)) % WORD)
                elif name in plain:
                    stack.append(plain[name])
                elif name == "stop":
                    return "returned", b""
                elif name in ("return", "revert"):
                    return "returned" if name == "return" else "reverted", read(*a)
                elif name in ("jump", "jumpi"):
                    if name == "jump" or a[1]:
                        if a[0] not in targets:
                            raise Fault("jump")
                        pc = a[0]
                elif name == "iszero":
                    stack.append(int(a[0] == 0))
                elif name == "not":
                    stack.append(WORD - 1 - a[0])
                elif name == "addmod":
                    stack.append((a[0] + a[1]) % a[2] if a[2] else 0)
                elif name == "mulmod":
                    stack.append(a[0] * a[1] % a[2] if a[2] else 0)
                elif name == "calldataload":
                    stack.append(int.from_bytes(data[a[0]:a[0] + 32].ljust(32, b"\0"), "big"))
                elif name == "calldatacopy":
                    store(a[0], data[a[1]:a[1] + a[2]].ljust(min(a[2], 2**20 + 1), b"\0"))
                elif name == "codecopy":
                    store(a[0], code[a[1]:a[1] + a[2]].ljust(min(a[2], 2**20 + 1), b"\0"))
                elif name == "mload":
                    stack.append(int.from_bytes(read(a[0], 32), "big"))
                elif name == "mstore":
                    store(a[0], a[1].to_bytes(32, "big"))
                elif name == "mcopy":
                    store(a[0], read(a[1], a[2]))
                elif name == "keccak":
                    hashed = read(*a)
                    left -= len(hashed)     # each byte takes as long as an instruction
                    if left > 0:
                        stack.append(int.from_bytes(keccak(hashed), "big"))
                elif name == "sload":
                    stack.append(storage.get(seat(me, a[0]), 0))
                elif name == "tload":
                    stack.append(transient.get(seat(me, a[0]), 0))
                elif name == "selfbalance":
                    stack.append(storage[seat(me, ETHER)])
                elif name == "extcodesize":
                    to = a[0] % 2**160
                    stack.append(len(storage.get((to, CODE), code)) if to == me or (to, CODE) in storage else int(bool(play.kind) or to in PARTNERS))
                elif name == "create":
                    place, answer = create(a[0], read(*a[1:]))
                    stack.append(place)
                elif name in ("call", "staticcall"):
                    value_, (start, size, out, most) = a[2] if name == "call" else 0, a[-4:]
                    sent = read(start, size)
                    reach(out, most)
                    good, answer = call(a[0], a[1], value_, sent, static or name == "staticcall")
                    store(out, answer[:most])
                    stack.append(int(good))
                elif name == "returndatasize":
                    stack.append(len(answer))
                elif name == "returndatacopy":
                    if a[1] + a[2] > len(answer):
                        raise Fault("answer")
                    store(a[0], answer[a[1]:a[1] + a[2]])
                elif static and (name in ("sstore", "tstore") or name.startswith("log")):
                    raise Fault("a change in a static call")
                elif name in ("sstore", "tstore"):
                    (storage if name == "sstore" else transient)[seat(me, a[0])] = a[1]
                elif name.startswith("log"):
                    events.append((me, a[2:], read(*a[:2])))
                elif name in ("pop", "jumpdest"):
                    pass
                else:
                    raise RuntimeError(f"the interpreter has no {name} at {here}")
            if len(stack) > 1024:
                raise Fault("stack")
        raise Unfinished
    except (Fault, IndexError):
        return "failed", b""


def answers(others):
    """The parts of a Play that say what the called contracts answer, from an example of the report."""
    named, later = lambda method: keccak(method.encode())[:4], others["later"]
    return dict(width=others.get("width", 4), replies=tuple((named(r["method"]), r["answer"]) for r in others["replies"]),
                later=later and (named(later["after"]), named(later["method"]), later["answer"]))


def number(rng, bits):
    kind = rng.random()
    if kind < 0.15:
        return rng.choice([0, 1, 2, 3, 2**bits - 1, 2**(bits - 1)])
    if kind < 0.45:
        return rng.randrange(rng.choice([5, 400, 10**4])) % 2**bits
    if kind < 0.6:
        return min(10**rng.randrange(0, 78), 2**bits - 1)
    if kind < 0.75:
        return max(0, 2**rng.randrange(bits) + rng.choice([-1, 0, 1]))
    return rng.getrandbits(rng.randrange(1, bits + 1))


def rich(rng, bits):
    """Mostly large amounts, for what people own and allow in other contracts."""
    return number(rng, bits) if rng.random() < 0.3 else min(10**rng.randrange(18, 30), 2**bits - 1)


def poor(rng, bits):
    """Often a number that also names a member of an enum."""
    return number(rng, bits) if rng.random() < 0.5 else rng.randrange(3) % 2**bits


def kinds(inputs):
    """The ABI types of all single values, with arrays written out."""
    each = [(m[1], int(m[2])) if (m := re.fullmatch(r"(.*)\[(\d+)\]", x["type"])) else (x["type"], 1) for x in inputs]
    return [kind for kind, count in each for _ in range(count)]


def unpacked(n):
    """The bytes of the string that a report shows as the number N."""
    out = []
    while n:
        n, byte = divmod(n - 1, 256)
        out.append(byte)
    return bytes(out[::-1])


def encoded(inputs, values, rng=None):
    """The arguments of a call. A string is a number or its bytes. With RNG the strings often lie in another way than
    the standard one, or not even inside of the data."""
    row = list(zip(kinds(inputs), values, strict=True))
    tails, order = {}, [i for i, (kind, _) in enumerate(row) if kind == "string"]
    wild = rng is not None and rng.random() < 0.4
    if wild:
        rng.shuffle(order)
    behind = b""
    for i in order:
        text = row[i][1] if isinstance(row[i][1], bytes) else unpacked(row[i][1])
        gap = rng.randbytes(rng.choice([0, 0, 1, 32])) if wild else b""
        size = max(0, len(text) + rng.choice([0, 0, 0, 0, 1, -1, 2**64, WORD - 32])) % WORD if wild else len(text)
        fill = rng.randbytes if wild else bytes
        tails[i] = len(behind) + len(gap)
        behind += gap + size.to_bytes(32, "big") + text + fill(-len(text) % 32)
    if wild and rng.random() < 0.3:
        behind = behind[:max(0, len(behind) - rng.randrange(40))]
    # A `UInt` can come in two words.
    width = [64 if kind in ("tuple", "(uint256,uint256)") else 32 for kind, _ in row]
    head = b""
    for i, (kind, value) in enumerate(row):
        at = sum(width) + tails.get(i, 0)
        if wild and kind == "string" and rng.random() < 0.1:
            at = rng.choice([0, at + 1, 2**64 - 1, 2**64, 2**64 + at, WORD - 4, WORD - 32])
        if match := re.fullmatch(r"bytes([1-9]|[12][0-9]|3[0-2])", kind):
            # Fixed bytes occupy the most significant end. Keep a bad argument
            # invalid by setting a padding bit if the value does not fit.
            bits = 8 * int(match[1])
            value = (value << (256 - bits)) | int(bits < 256 and not 0 <= value < 1 << bits)
        head += (at if kind == "string" else value % 2**(8 * width[i])).to_bytes(width[i], "big")
    return head + behind


def arguments(rng, inputs, people=PEOPLE, wild=False, number=number):
    def value(kind):
        if kind == "address":
            return rng.choice(people)
        if kind == "bool":
            return rng.randrange(2)
        if kind == "string":
            size = rng.choice([0, 1, 31, 32, 33, 64, rng.randrange(100)])
            return bytes(rng.choice([0, 97, 255, rng.randrange(256)]) for _ in range(size))
        if m := re.fullmatch(r"(u?)int(\d+)", kind):
            return number(rng, int(m[2]) - (not m[1]))
        raise SystemExit(f"no random values of the type {kind}")
    return encoded(inputs, [value(kind) for kind in kinds(inputs)], rng if wild else None)


def filled(code, fields):
    """CODE with the bytes that a creation has written into it. FIELDS are pairs of a place and these bytes."""
    out = bytearray(code)
    for at, new in fields:
        out[at:at + len(new)] = new
    return bytes(out)


def dirty(rng, words):
    """The words with one bit changed, often a high one, so that a value is outside of its type."""
    if len(words) < 32:
        return words
    at = 32 * rng.randrange(len(words) // 32) + rng.choice([0, rng.randrange(32)])
    return words[:at] + bytes([words[at] ^ 1 << rng.randrange(8)]) + words[at + 1:]


def surface(package):
    """The inputs of the constructor, and each method with its selector and its inputs."""
    hints = json.loads((package / "hints.json").read_text())
    abi = json.loads((package / "abi.json").read_text())
    entries = {f["name"]: f["inputs"] for f in abi if f["type"] == "function"}
    first = next((f["inputs"] for f in abi if f["type"] == "constructor"), [])
    methods = [(m["signature"], bytes.fromhex(m["selector"][2:]), entries[m["signature"].split("(")[0]]) for m in hints["methods"]]
    if any(f["type"] == "receive" for f in abi):
        methods.append(("receive()", b"", []))
    return first, methods


class Calls:
    """Random histories of the original: every call with the state before it, the outcome and what the creation of this history
    has written into the code. PLACES are the fields there, each with its first byte and its length, and CODE does not know
    their values. An altered image runs with the same ones. PEERS are the packages of its certified callees. There are three contracts of each, and people call them too. LIBRARY is the code of
    its library."""
    def __init__(self, package, creation, code, count, seed, report, peers=(), library=None, clock=None, places=()):
        first, methods = surface(package)
        rng, self.rows, self.passed = random.Random(seed), [], Counter({name: 0 for name, *_ in methods})
        self.births, self.code = [], code
        names = {name for _, name, _ in disassemble(code)}
        # A sequence of calls takes less than 10^8 seconds.
        starts = [1_800_000_000, 2**clock - 10**8] if clock else [1_800_000_000]
        people = [*PEOPLE, *PARTNERS] if names & {"call", "staticcall"} and not peers else PEOPLE
        born = [(folder, core.read_image(folder / "creation.hex"), *surface(folder)) for folder in peers]
        crew = {PEERS + n: row for n, row in enumerate(row for row in born for _ in range(3))}
        clients = [*PEOPLE, ME]
        people = [*people, *crew, *crew]

        def draw():
            # Methods that have seldom succeeded are called more often.
            name, data, inputs = rng.choices(methods, [1 / (5 + self.passed[name]) for name, *_ in methods])[0]
            return name, data + arguments(rng, inputs, people, True, poor if crew else number)

        selectors = {name: (data, inputs) for name, data, inputs in methods}

        def given(name, x):
            data, inputs = selectors[name]
            return data + encoded(inputs, x["arguments"])

        def example(x, name):
            """A call of the report: the method, the input, the caller, the ether, the time and the others."""
            play, back = Play(), (x["others"] or {}).get("callsBack")
            if x["others"]:
                play = Play("insists" if back else "word", x["others"]["answer"], *((given(back["method"], back), back["pays"]) if back else ()))
                play = play._replace(**answers(x["others"]))
            return name, given(name, x), x["sender"], x["value"], x["time"], play

        def similar(name, data, caller, value, _, play):
            """The same call at another time and often with one change."""
            kind = rng.randrange(8)
            if kind == 0 and len(data) > 4:
                at = 4 + 32 * rng.randrange((len(data) - 4) // 32)
                word = (int.from_bytes(data[at:at + 32], "big") + rng.choice([-1, 1])) % WORD
                data = data[:at] + word.to_bytes(32, "big") + data[at + 32:]
            elif kind == 1:
                caller = rng.choice(people)
            elif kind == 2:
                value = max(0, value + rng.choice([-1, 1]))
            elif kind == 3:
                play = play._replace(word=rng.choice([0, 1, number(rng, 256)]))
            elif kind == 4 and play.more is not None:
                play = play._replace(more=rng.choice([0, 1, 2]))
            elif kind == 5 and play.back:
                play = play._replace(back=draw()[1])
            return name, data, caller, value, play

        told = [(x["creation"] or report["example"], [example(y, y["method"]) for y in x["after"]] + [example(x, m["signature"])] * (not x["inside"]))
                for m in report["methods"] if (x := m["example"])]

        def world():
            """The storage of the certified callees after their creation."""
            storage = {(LIBRARY, CODE): library} if library else {}
            for place, (folder, init, inputs, _) in crew.items():
                for _ in range(500):
                    status, out, _, after = execute(init + arguments(rng, inputs, clients, number=rich), storage, b"", rng.choice(clients), 0, 1_700_000_000, me=place)
                    if status == "returned":
                        break
                else:
                    raise SystemExit(f"no random arguments suit the constructor of {folder.name}")
                storage = after | {(place, CODE): out}
            return storage

        def visit(own, storage, time):
            """The storage after somebody has called a certified callee, for example to approve a payment."""
            place = rng.choice(list(crew))
            _, data, inputs = rng.choice(crew[place][3])
            after = execute(storage[place, CODE], storage, data + arguments(rng, inputs, clients, number=rich), rng.choice(PEOPLE), 0, time, Play(main=own), me=place)[3]
            return storage if after is None else after

        def install(x, args):
            """The outcome of a creation, and what it writes into the code."""
            result = execute(creation + args, world(), b"", x["sender"], x["value"], x["time"])
            fields = tuple((at, result[1][at:at + n]) for at, n in places) if result[0] == "returned" else ()
            assert result[0] != "returned" or result[1] == filled(code, fields), "the constructor installs something else"
            return result, fields

        def follow(storage, fields, steps):
            """The state after the calls of an example."""
            for name, *call in steps:
                result = execute(filled(code, fields), storage, *call)
                assert result[0] == "returned", f"the example of {name} in the report fails here"
                self.rows.append((name, storage, tuple(call), result, fields))
                self.passed[name] += 1
                storage = result[3]
            return storage
        around, made = world(), Counter(returned=0)
        example = report["example"]
        while len(self.births) < count // 4:
            data, sender, value = arguments(rng, first, people, True), rng.choice(PEOPLE), rng.choice([0, 0, 0, 1, 10**18])
            if example and rng.random() < 0.5:
                data, sender, value = encoded(first, example["arguments"], rng), example["sender"], example["value"]
            change = rng.randrange(6)
            if change == 0:
                data = data[:rng.randrange(len(data) + 1)]
            elif change == 1:
                data += rng.randbytes(rng.choice([1, 32, 45]))
            elif change == 2:
                data = dirty(rng, data)
            call = data, sender, value, rng.choice([*starts, min(2**32, 2**(clock or 256) - 1), example["time"] if example else 1])
            result = execute(creation + data, around, b"", *call[1:])
            made[result[0]] += 1
            self.births.append((around, call, result))
        self.made = made
        if crew:
            # The examples of Lean play the callees as partners, which these are not.
            told = []
        for made, steps in told:
            state, fields = install(made, encoded(first, made["arguments"]))
            follow(state[3], fields, steps)
        while len(self.rows) < count:
            made, steps = rng.choice(told) if told and rng.random() < 0.5 else (None, [])
            for _ in range(500):
                time = steps[-1][4] if steps else rng.choice(starts)
                if made and clock and rng.random() < 0.3:
                    # Later than in the example, where the calls that need no more than time still succeed.
                    time = starts[1]
                state, fields = (install(made, encoded(first, made["arguments"])) if made else
                                 install(dict(sender=PEOPLE[0], value=0, time=time), arguments(rng, first, people)))
                if state[0] == "returned":
                    break
            else:
                raise SystemExit("no random arguments suit the constructor")
            own, storage = filled(code, fields), state[3]
            # A copy, since the state is also the recorded outcome of the last call.
            storage = dict(follow(storage, fields, steps[:-1]))
            storage[ETHER] += rng.choice([0, 10**6, 10**18])
            for _ in range(100 if crew else 25):
                time += rng.choice([0, 0, 1, 100, 10**5])
                for _ in range(rng.randrange(8) if crew else 0):
                    storage = visit(own, storage, time)
                if steps and rng.random() < 0.4:
                    name, data, caller, value, play = similar(*rng.choice(list({step[0]: step for step in steps}.values())))
                else:
                    (name, data), caller, value = draw(), rng.choice(PEOPLE if crew else people), rng.choice([0, 0, 0, 0, 0, 0, 1, 10**18])
                    play = Play(None, rng.choice([0, 1, 1, 1, number(rng, 256)]), draw()[1], rng.choice([None, 0, 1]))
                if data and rng.random() < 0.03:
                    data = data[:rng.randrange(len(data) + 1)]
                elif rng.random() < 0.08:
                    data = data[:4] + dirty(rng, data[4:])
                call = data, caller, value, time, play
                result = execute(own, storage, *call)
                self.rows.append((name, storage, call, result, fields))
                if result[0] == "returned":
                    self.passed[name] += 1
                    storage, steps = result[3], [*steps, (name, *call)]

    def keep(self, method, ends=(), heads=()):
        """Forget the calls of all other methods. Returns the places in CODE that this one comes to, or with ENDS only those
        that a call with such an end comes to after the last of the HEADS of loops."""
        global REACHED
        self.rows, places = [row for row in self.rows if row[0] == method], set()
        try:
            for _, storage, call, _, fields in self.rows:
                own = filled(self.code, fields)
                REACHED = own, set(), heads if ends else ()
                end = execute(own, storage, *call)[0]
                if not ends or end in ends:
                    places |= REACHED[1]
            return places
        finally:
            REACHED = None

    def differ(self, other, library=None):
        """The first call that tells another image from the original, or None. LIBRARY is another code of the library."""
        for name, storage, call, result, fields in self.rows:
            found = execute(filled(other, fields), storage | {(LIBRARY, CODE): library} if library else storage, *call)
            if library and found[3]:
                found[3][LIBRARY, CODE] = storage[LIBRARY, CODE]
            if found != result:
                return dict(method=name, storage={str(k): v.hex() if isinstance(v, bytes) else hex(v) for k, v in storage.items()}, data=call[0].hex(), caller=call[1],
                            value=call[2], time=call[3], others=repr(call[4]), expected=[result[0], result[1].hex()], found=[found[0], found[1].hex()])
        return None


    def born(self, other):
        """The same for the creation code: the first creation that differs."""
        for around, (data, *call), result in self.births:
            found = execute(other + data, around, b"", *call)
            # The code is part of the outcome.
            if found != result:
                return dict(method="constructor", data=data.hex(), caller=call[0], value=call[1], time=call[2],
                            expected=[result[0], result[1].hex()], found=[found[0], found[1].hex()])
        return None


def inside(code, hints):
    """The instructions between the head of a loop and the last jump back to it."""
    rows = list(disassemble(code))
    heads = {l["cut"] for l in hints.get("loops", [])}
    out = set()
    for cut in hints["cuts"]:
        if cut["id"] in heads:
            back = [pc for pc, name, x in rows if name.startswith("push") and x == cut["pc"] and pc > cut["pc"]]
            out |= {pc for pc, *_ in rows if back and cut["pc"] <= pc <= max(back)}
    return out


def around(code, hints, reach=10):
    """The instructions of the arms of each join, or the last ones before it, and the first ones behind it."""
    pcs = [pc for pc, *_ in disassemble(code)]
    out = set()
    for cut in joins(hints):
        at = pcs.index(cut["pc"])
        first = pcs.index(cut["split"]) if "split" in cut else max(0, at - reach)
        out |= set(pcs[first:at + reach])
    return out


def joins(hints):
    return [c for c in hints["cuts"] if c["kind"] == "join"]


def stories(hints, lies):
    """The hints, and with `lies` the same with less said about the joins."""
    out = [copy.deepcopy(hints)]
    if lies:
        silent, blind = copy.deepcopy(hints), copy.deepcopy(hints)
        for cut in joins(silent):
            cut["law"] = []
        blind["cuts"] = [c for c in blind["cuts"] if c["kind"] != "join"]
        out += [silent, blind]
    return out


def changes(code, places, rng):
    """All single changes at these places, in a random order."""
    out = []
    for pc, name, x in disassemble(code):
        if pc not in places:
            continue
        for group in GROUPS:
            if name in group:
                out += [(pc, name, new, bytes([OPS[new][0]])) for new in group if new != name]
        if name.startswith("dup"):
            out += [(pc, name, f"dup{n}", bytes([0x7f + n])) for n in range(1, 17) if f"dup{n}" != name]
        elif name.startswith("swap"):
            out += [(pc, name, f"swap{n}", bytes([0x8f + n])) for n in range(1, 17) if f"swap{n}" != name]
        elif name.startswith("push") and x is not None:
            size = int(name[4:])
            for new in {x + 1, x - 1, x ^ 1 << rng.randrange(8 * size), 0, 256**size - 1} - {x}:
                if 0 <= new < 256**size:
                    out.append((pc + 1, f"{name} {x:#x}", f"{new:#x}", new.to_bytes(size, "big")))
    # Every place counts the same, however many changes it has.
    by = {}
    for change in out:
        by.setdefault(change[0], []).append(change)
    for row in by.values():
        rng.shuffle(row)
    order = [(i, rng.random(), c) for row in by.values() for i, c in enumerate(row)]
    return [c for *_, c in sorted(order, key=lambda t: t[:2])]


def mild(change):
    """Whether the engine can probably follow the code after the change: another number, or another word of the same stack in a
    computation. Another place in the stack, the memory or the storage mostly leads away from the hints."""
    _, old, new, _ = change
    return old.startswith(("push", "dup")) or {old, new} <= {*GROUPS[0], "iszero", "not"} - {"keccak"}


def hurried(seconds):
    """From now on `core.lean` gives up after this time. `main` undoes this and the next one."""
    whole, bound = core.lean, core.BOUND

    def lean(*args, **more):
        start = monotonic()
        out, err, code = whole(*args, **more)
        # GNU says 137, or dies as well, and others say 124. Lean can also be killed for another reason, but then earlier.
        if code == 124 or code in (137, -9) and monotonic() - start >= seconds:
            raise TimeoutError(f"after {seconds} s")
        return out, err, code
    # Neither Lean nor its clock outlives this script.
    core.lean, core.BOUND = lean, [*bound, "timeout", "--signal=KILL", str(seconds), *bound]


def restricted(method, effort=None, paths=(), clock=None):
    """A check like `core.check` of the paths of one method that the code BEFORE does not have. Such a run never ends with a
    theorem. If no path is open, all that it reports are the paths left out. EFFORT limits each path, in thousands of heartbeats, and PATHS names the kinds to check."""
    whole, extra = core.certificate, local()

    def certificate(*args, **kwargs):
        head = "set_option hence.core.first"
        # The names of the paths are `2.40 exchange(...), return at pc 7`.
        labels = "|".join(f" {method}, {kind}" for kind in paths) or f" {method}"
        rows = f"set_option hence.core.only {core.quote(labels)}\nset_option hence.core.since {core.quote(extra.before.hex())}\n"
        if extra.idle or effort:
            rows += f"set_option hence.core.effort {1 if extra.idle else effort}\n"
        return whole(*args, **kwargs).replace(head, rows + head, 1)

    def check(main, others, before, idle=False):
        """If it is IDLE it has no time for a proof, so it only succeeds where nothing is left to prove."""
        extra.before, extra.idle = before, idle
        try:
            core.check(main, others, core.BLOCK, True, clock, alone=True)
        except RuntimeError as exc:
            if not re.fullmatch(r"the certificate failed for no stated reason(\n[1-9]\d* open conditions)+", str(exc)):
                raise
        else:
            raise RuntimeError(f"the options for {method} leave nothing out")
    core.certificate = certificate
    return check


def little(mutants, counts, reasons):
    """Why the run says too little about the checker. It names an open condition, a price or a place in the storage only if it
    followed the changed code. Most of the other mutants jump or reach into the stack where the engine cannot follow."""
    if not mutants:
        return ["no instruction was changed"]
    judged = sum(reasons[k] for k in ("condition", "gas", "layout")) + sum(counts[k] for k in ("equal", "HOLE"))
    before = sorted(reasons.keys() - {"condition", "gas", "layout", "hints", "unsupported"})
    return [text for text, bad in (
        (f"no answer for {counts['no answer']} of {mutants} mutants", 4 * counts["no answer"] > mutants),
        (f"mutants were rejected before the checker came to their code: {', '.join(before)}", before),
        (f"only {judged} of {mutants} mutants were judged by what they do", mutants >= 10 and 5 * judged < 2 * mutants)) if bad]


def told(exc):
    """The first open condition of a rejection. If the code of a library is wrong, the reason is what is open there."""
    first = exc.open[0]
    reason = first.get("reason", exc.reason) if exc.reason == "callee" else exc.reason
    false = any(x.startswith("the condition is false for ") for x in first.get("assumptions", ()))
    return f"{reason}{', false for some numbers' if false else ''}, {first['method']}, {first.get('path')}"


def main():
    saved = core.lean, core.BOUND, core.certificate
    try:
        return run()
    finally:
        core.lean, core.BOUND, core.certificate = saved


def run():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("source", type=Path)
    ap.add_argument("--callee", type=Path, action="append", default=[], metavar="SOURCE", help="a contract that SOURCE creates or calls as certified")
    ap.add_argument("--count", type=int, default=24)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--library", choices=("asks", "answers"), help="put shared mathematics into a library, and change the contract or the library")
    ap.add_argument("--calls", type=int, default=4000, help="calls that compare a proved mutant with the original")
    ap.add_argument("--seconds", type=int, default=1800, help="how long the check of one mutant may take")
    ap.add_argument("--only", metavar="METHOD", help="check the paths of this method only, for example 'pay(address,uint256)'")
    ap.add_argument("--clock", type=int, metavar="N", help="as for hence build: the certificate assumes block times below 2^N, N at least 32")
    ap.add_argument("--effort", type=int, help="with --only: what one path may take, in thousands of heartbeats")
    ap.add_argument("--paths", type=lambda text: tuple(text.split(",")), default=(), metavar="KINDS",
                    help="with --only: check only these kinds of paths, for example success,revert")
    ap.add_argument("--supported", action="store_true",
                    help="with --only: count only mutants that the engine can follow and that change a path that is checked")
    where = ap.add_mutually_exclusive_group()
    where.add_argument("--loops", action="store_true", help="change instructions inside of loops only")
    where.add_argument("--joins", action="store_true", help="change instructions around joins only, and weaken the hints about them")
    where.add_argument("--creation", action="store_true", help="change the creation code instead of the runtime")
    args = ap.parse_args()
    if args.only and args.creation:
        ap.error("--only is about the runtime")
    if args.clock is not None and args.clock < 32:
        ap.error("--clock is at least 32")
    if (args.effort or args.paths or args.supported) and not args.only:
        ap.error("--effort, --paths and --supported need --only")
    if args.paths and args.loops and set(args.paths) <= set(ENDS):
        ap.error("a call that ends has left all loops, so --loops needs other --paths")
    inner = args.library == "answers"
    if inner and (args.only or args.creation or args.joins):
        ap.error("--library answers changes any place in the runtime of the library, or with --loops those in its loops")
    # A rejection that a missing solver may have caused says nothing about the mutant.
    core.core_solvers.find()
    core.tactics("compiled", "core_mutants")
    rng, counts, reasons, holes, original = random.Random(args.seed), Counter(), Counter(), 0, {}
    with TemporaryDirectory(prefix="hence-mutants-") as tmp:
        package = Path(tmp) / "package"
        linked = [(path.resolve(), Path(tmp) / path.stem) for path in args.callee]
        nothing = dict(example=None, methods=[], storage={}, engraved={})
        # With --only there is no proof of the whole, and so no example in a report.
        with patch.object(core, "verify", lambda *_, **__: nothing) if args.only else nullcontext():
            for path, folder in linked:
                core.build(path, folder, core.BLOCK)
            report = core.build(args.source.resolve(), package, core.BLOCK, linked, clock=args.clock, address=LIBRARY if args.library else None)
        whole, others = core.member(args.source.resolve(), package), [core.member(*row) for row in linked]
        if args.only:
            found, *_, example = core_tries.search([whole, *others]) or ({}, None)
            report = dict(example=example, methods=[dict(signature=name, example=x) for name, x in found.items()])
        creation, runtime, hints = whole.creation, whole.runtime, whole.hints
        written = [(at, n) for _, at, n, _ in core.engraved(hints, len(runtime))]
        if args.library and not whole.library:
            raise SystemExit(f"{args.source.name} has no mathematics that a library could compute")
        calls = Calls(package, creation, runtime, args.calls, args.seed, report,
                      [folder for part, (_, folder) in zip(others, linked) if part.name in whole.peers and not args.only],
                      whole.library and whole.library.runtime, args.clock, written)
        print(json.dumps({"calls": len(calls.rows), "successful": calls.passed, "creations": calls.made}), flush=True)
        # A record that changes later could hide a difference or invent one. The original shows both.
        if calls.differ(runtime) or calls.born(creation):
            raise SystemExit("the original does not repeat its own history, so the comparison is broken")
        check, reached = None, None
        if args.only:
            if args.only not in calls.passed:
                raise SystemExit(f"{args.source.name} has no method {args.only}, only {', '.join(calls.passed)}")
            check = restricted(args.only, args.effort, args.paths, args.clock)
            started = {l["cut"] for l in hints.get("loops", [])}
            reached = calls.keep(args.only, [ENDS[k] for k in args.paths] if set(args.paths) <= set(ENDS) else (),
                                 {c["pc"] for c in hints["cuts"] if c["id"] in started})
            # The original has no path that it does not have.
            try:
                check(whole, others, runtime, idle=True)
            except core.Rejected as exc:
                raise SystemExit(f"hence.core.since does not leave out equal paths: {exc.open[:1]}")
        if inner:
            creation, runtime, hints = whole.library.creation, whole.library.runtime, whole.library.hints
        offset = hints["creation"]["runtimeOffset"]
        code = creation[:offset] if args.creation else runtime
        places = (inside(runtime, hints) if args.loops else around(runtime, hints) if args.joins else
                  {pc for pc, *_ in disassemble(code)})
        if not args.creation and not inner:
            # Whatever stands at the place of a field, the constructor overwrites it.
            places -= {at - 1 for at, _ in written}
        if reached is not None:
            places &= reached
        if not places:
            raise SystemExit(f"{args.source.name} has no such instructions")

        turn, taken, skipped = Lock(), [], Counter()

        def judge(change):
            pc, _, _, new = change
            if args.supported and len(taken) >= args.count:
                return None
            image, init = runtime, creation[:pc] + new + creation[pc + len(new):]
            if not args.creation:
                image = runtime[:pc] + new + runtime[pc + len(new):]
                init = creation[:offset] + image + creation[offset + len(runtime):]
            answers = []
            for tale in stories(hints, args.joins and not args.only):
                try:
                    altered = replace(whole.library if inner else whole, creation=init, runtime=image, hints=tale)
                    if inner:
                        altered = replace(whole, library=altered)
                    if check:
                        if args.paths or args.supported:
                            reason = None
                            try:
                                check(altered, others, runtime, idle=True)
                            except core.Rejected as exc:
                                reason = exc.reason
                            if args.supported:
                                with turn:
                                    if reason in (None, "unsupported", "hints"):
                                        skipped[reason or "not checked"] += 1
                                        return None
                                    if len(taken) >= args.count:
                                        return None
                                    taken.append(pc)
                            elif not reason:
                                return image, "not checked", ""
                        check(altered, others, runtime)
                    else:
                        core.check(altered, others, core.BLOCK, True, args.clock)
                    return init if args.creation else image, "proved", ""
                except core.Rejected as exc:
                    answers.append(("rejected", told(exc)))
                except RuntimeError as exc:
                    answers.append(("crashed", str(exc)[-200:].replace("\n", " ")))
                except TimeoutError as exc:
                    answers.append(("no answer", str(exc)))
            return init if args.creation else image, *min(answers)
        hurried(args.seconds)
        chosen = changes(code, places, rng)
        chosen = [c for c in chosen if mild(c)] if args.supported else chosen[:args.count]
        with ThreadPoolExecutor(args.jobs) as pool:
            waiting = {pool.submit(judge, c): c for c in chosen}
            for done in as_completed(waiting):
                (pc, old, new, _), answer = waiting[done], done.result()
                if answer is None:
                    continue
                image, verdict, why = answer
                found = calls.born(image) if args.creation else calls.differ(whole.runtime, image) if inner else calls.differ(image)
                result = verdict if verdict != "proved" else ("equal so far" if args.paths else "equal") if found is None else "LOOK" if args.paths else "HOLE"
                if verdict == "rejected" and found is None:
                    result = "rejected, no call differs"
                counts[result] += 1
                if verdict == "rejected":
                    reasons[why.split(",")[0]] += 1
                holes += result in ("HOLE", "LOOK")
                print(f"{pc:5} {old:>14} -> {new:14} {result:26} {why[:110]}", flush=True)
                if result in ("HOLE", "LOOK"):
                    print(json.dumps(found), flush=True)
                if check and why.startswith("condition") and "false for some numbers" not in why and not original:
                    # All paths that are checked, not only those that this mutant changes: the next one can change others.
                    start = monotonic()
                    try:
                        check(whole, others, b"")
                        original["original"] = "passes"
                    except (core.Rejected, TimeoutError) as exc:
                        # Without --effort SOURCE has to verify, so this would be a fault of the control.
                        if not args.effort:
                            raise
                        original["original"] = "open too, " + (told(exc) if isinstance(exc, core.Rejected) else str(exc))
                    print(f"      the original: {original['original']}, after {monotonic() - start:.0f} s", flush=True)
    faults = [] if args.only else little(len(chosen), counts, reasons)
    for line in faults:
        print(line)
    print(json.dumps({"source": args.source.name, "mutants": len(taken) if args.supported else len(chosen), **counts, **original,
                      "reasons": reasons} | ({"skipped": skipped} if args.supported else {})))
    return 1 if holes or counts["crashed"] or faults else 0


if __name__ == "__main__":
    sys.exit(main())
