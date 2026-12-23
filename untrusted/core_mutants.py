#!/usr/bin/env python3
"""Change one instruction of a verified contract and see whether the certificate notices.

  core_mutants.py SOURCE [--count N] [--seed S] [--jobs J] [--loops | --joins] [--calls C]

Every mutant keeps the hints of the original, so only the bytes are wrong. The
checker has to reject a mutant or prove it. A proved mutant is run next to the
original on random call sequences by the interpreter below, which shares no code
with the engine. A different answer, storage, event or call is a hole in the checker,
and the exit code is 1. With --loops only instructions inside of loops change. With
--joins only those just before and behind a place where paths go on as one. Then the
hints lie too: the checker also gets each mutant without the law of the joins and
without the joins, and none of these may hide what the change does.

Half of the sequences start with the calls that the report names as an example of
some method, and go on with calls like them. Each example has to succeed here too.
Other contracts are played by partners that answer with one word, fail, say
nothing or call back once. This does not cover contracts that create others or
need the package of another one. A rejected mutant that no call tells from the
original is no error: it may cost more gas, or the calls miss it.
The first line says how many calls of each method succeeded, so it shows what they miss.
"""
import argparse
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor
import copy
from dataclasses import replace
import json
from pathlib import Path
import random
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
from backend.core.evm import NAMES, OPS, disassemble, keccak

WORD = 2**256
ME, PEOPLE = 0xC0DE, (0xA11CE, 0xB0B)
PARTNERS = {0x57000001: "word", 0x57000002: "word", 0x57000003: "fails", 0x57000004: "silent", 0x57000005: "back", 0x57000006: "insists"}
# What the called contracts do: all the same if there is a kind and otherwise as the table says, the word
# that they answer with, and the input of the call back. It pays the ether that they got and `more`.
Play = namedtuple("Play", "kind word back more", defaults=(None, 1, b"", None))
GAS = 10**7
# The balance of the contract stands next to its storage.
ETHER = -1
STEPS = 200_000
# Instructions that take and give the same number of words. Any of them can stand for any other.
GROUPS = [("add", "sub", "mul", "div", "mod", "lt", "gt", "slt", "sgt", "eq", "and", "or", "xor", "shl", "shr", "byte", "keccak"),
          ("iszero", "not", "sload", "tload", "mload", "calldataload"), ("mulmod",), ("mstore", "sstore", "tstore", "return", "revert"),
          ("caller", "callvalue", "calldatasize", "timestamp", "self", "gas")]


class Fault(Exception):
    pass


def execute(code, storage, data, caller, value, *rest):
    """The outcome of one call: status, answer, events and storage. Gas is not counted. The calls to
    others are events too, together with what a call back has seen."""
    storage, events = dict(storage), []
    status, out = enter(code, (storage, {}, events), data, caller, value, *rest)
    return status, out, *((events, storage) if status == "returned" else ([], None))


def enter(code, world, data, caller, value, *rest):
    """Run one frame on the storage, the transient storage and the events, which a failure restores."""
    before = [copy.copy(x) for x in world]
    world[0][ETHER] = world[0].get(ETHER, 0) + value
    status, out = frame(code, *world, data, caller, value, *rest)
    if status != "returned":
        for x, old in zip(world, before):
            x.clear()
            x.extend(old) if isinstance(x, list) else x.update(old)
    return status, out


def frame(code, storage, transient, events, data, caller, value, time=1, play=Play(), static=False, depth=0):
    targets = {pc for pc, name, _ in disassemble(code) if name == "jumpdest"}
    stack, memory, pc, answer = [], bytearray(), 0, b""

    def reach(start, size):
        if size:
            if start + size > 2**20:
                raise Fault("memory")
            memory.extend(bytes(max(0, (start + size + 31) // 32 * 32 - len(memory))))

    def read(start, size):
        reach(start, size)
        return bytes(memory[start:start + size])

    def store(start, value):
        reach(start, len(value))
        memory[start:start + len(value)] = value

    def call(gas, to, value, data, quiet):
        """Whether the partner succeeds, and its answer."""
        to %= 2**160
        if static and value:
            raise Fault("ether from a static call")
        events.append(("call", quiet, gas, to, value, data))
        kind = play.kind or PARTNERS.get(to)
        if storage[ETHER] < value or depth > 20:
            return False, b""
        if to == ME:
            storage[ETHER] -= value
            status, out = enter(code, (storage, transient, events), data, ME, value, time, play, quiet, depth + 1)
            storage[ETHER] += value * (status != "returned")
            return status == "returned", out
        if kind == "fails":
            return False, b"\x01\x02\x03\x04"
        storage[ETHER] -= value
        if kind in ("back", "insists") and depth == 0:
            paid = 0 if play.more is None else value + play.more
            events.append(("back", *enter(code, (storage, transient, events), play.back, to, paid, time, play, quiet, 1)))
            if kind == "insists" and events[-1][1] != "returned":
                storage[ETHER] += value
                return False, b""
        return True, play.word.to_bytes(32, "big") * 4 if kind in ("word", "back", "insists") else b""

    signed = lambda x: x - WORD if x >> 255 else x
    binary = {
        "add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "div": lambda a, b: a // b if b else 0,
        "mod": lambda a, b: a % b if b else 0, "lt": lambda a, b: a < b, "gt": lambda a, b: a > b, "eq": lambda a, b: a == b,
        "slt": lambda a, b: signed(a) < signed(b), "sgt": lambda a, b: signed(a) > signed(b), "and": lambda a, b: a & b,
        "or": lambda a, b: a | b, "xor": lambda a, b: a ^ b, "shl": lambda a, b: b << a if a < 256 else 0,
        "shr": lambda a, b: b >> a if a < 256 else 0, "byte": lambda a, b: b >> 8 * (31 - a) & 255 if a < 32 else 0}
    plain = {"caller": caller, "callvalue": value, "calldatasize": len(data), "timestamp": time, "self": ME, "codesize": len(code),
             "gas": GAS}
    try:
        for _ in range(STEPS):
            name = NAMES.get(code[pc], "invalid") if pc < len(code) else "stop"
            here, pc = pc, pc + 1
            if name.startswith("push"):
                size = int(name[4:])
                stack.append(int.from_bytes(code[pc:pc + size].ljust(size, b"\0"), "big"))
                pc += size
            elif name.startswith("dup"):
                stack.append(stack[-int(name[3:])])
            elif name.startswith("swap"):
                n = int(name[4:]) + 1
                stack[-1], stack[-n] = stack[-n], stack[-1]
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
                    stack.append(int.from_bytes(keccak(read(*a)), "big"))
                elif name == "sload":
                    stack.append(storage.get(a[0], 0))
                elif name == "tload":
                    stack.append(transient.get(a[0], 0))
                elif name == "selfbalance":
                    stack.append(storage[ETHER])
                elif name == "extcodesize":
                    stack.append(len(code) if a[0] % 2**160 == ME else int(bool(play.kind) or a[0] % 2**160 in PARTNERS))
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
                    (storage if name == "sstore" else transient)[a[0]] = a[1]
                elif name.startswith("log"):
                    events.append((a[2:], read(*a[:2])))
                elif name in ("pop", "jumpdest"):
                    pass
                else:
                    raise RuntimeError(f"the interpreter has no {name} at {here}")
            if len(stack) > 1024:
                raise Fault("stack")
        raise Fault("steps")
    except (Fault, IndexError):
        return "failed", b""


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


def arguments(rng, inputs, people=PEOPLE):
    out = b""
    each = [(m[1], int(m[2])) if (m := re.fullmatch(r"(.*)\[(\d+)\]", x["type"])) else (x["type"], 1) for x in inputs]
    for kind in (kind for kind, count in each for _ in range(count)):
        if kind == "address":
            word = rng.choice(people)
        elif kind == "bool":
            word = rng.randrange(2)
        elif m := re.fullmatch(r"(u?)int(\d+)", kind):
            word = number(rng, int(m[2]) - (not m[1]))
        else:
            raise SystemExit(f"no random values of the type {kind}")
        out += word.to_bytes(32, "big")
    return out


class Calls:
    """Random histories of the original: every call with the state before it and the outcome."""
    def __init__(self, package, creation, code, count, seed, report):
        hints = json.loads((package / "hints.json").read_text())
        abi = json.loads((package / "abi.json").read_text())
        entries = {f["name"]: f["inputs"] for f in abi if f["type"] == "function"}
        first = next((f["inputs"] for f in abi if f["type"] == "constructor"), [])
        methods = [(m["signature"], bytes.fromhex(m["selector"][2:]), entries[m["signature"].split("(")[0]]) for m in hints["methods"]]
        if any(f["type"] == "receive" for f in abi):
            methods.append(("receive()", b"", []))
        rng, self.rows, self.passed = random.Random(seed), [], Counter({name: 0 for name, *_ in methods})
        names = {name for _, name, _ in disassemble(code)}
        if "create" in names:
            raise SystemExit("the interpreter has no CREATE")
        people = [*PEOPLE, *PARTNERS] if names & {"call", "staticcall"} else PEOPLE

        def draw():
            name, data, inputs = rng.choice(methods)
            return name, data + arguments(rng, inputs, people)

        words = lambda x: b"".join((n % WORD).to_bytes(32, "big") for n in x["arguments"])
        selectors = {name: data for name, data, _ in methods}

        def example(x, name):
            """A call of the report: the method, the input, the caller, the ether, the time and the others."""
            play, back = Play(), (x["others"] or {}).get("callsBack")
            if x["others"]:
                play = Play("insists" if back else "word", x["others"]["answer"], *((selectors[back["method"]] + words(back), back["pays"]) if back else ()))
            return name, selectors[name] + words(x), x["sender"], x["value"], x["time"], play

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

        def install(x, args):
            return execute(creation + args, {}, b"", x["sender"], x["value"], x["time"])

        def follow(storage, steps):
            """The state after the calls of an example."""
            for name, *call in steps:
                result = execute(code, storage, *call)
                assert result[0] == "returned", f"the example of {name} in the report fails here"
                self.rows.append((name, storage, tuple(call), result))
                self.passed[name] += 1
                storage = result[3]
            return storage
        for made, steps in told:
            follow(install(made, words(made))[3], steps)
        while len(self.rows) < count:
            made, steps = rng.choice(told) if told and rng.random() < 0.5 else (None, [])
            for _ in range(500):
                time = steps[-1][4] if steps else 1_800_000_000
                state = (install(made, words(made)) if made else
                         install(dict(sender=PEOPLE[0], value=0, time=time), arguments(rng, first, people)))
                if state[0] == "returned":
                    break
            else:
                raise SystemExit("no random arguments suit the constructor")
            assert state[1] == code, "the constructor installs something else"
            storage = state[3]
            # A copy, since the state is also the recorded outcome of the last call.
            storage = dict(follow(storage, steps[:-1]))
            storage[ETHER] += rng.choice([0, 10**6, 10**18])
            for _ in range(25):
                time += rng.choice([0, 0, 1, 100, 10**5])
                if steps and rng.random() < 0.4:
                    name, data, caller, value, play = similar(*steps[-1])
                else:
                    (name, data), caller, value = draw(), rng.choice(people), rng.choice([0, 0, 0, 0, 0, 0, 1, 10**18])
                    play = Play(None, rng.choice([0, 1, 1, 1, number(rng, 256)]), draw()[1], rng.choice([None, 0, 1]))
                if data and rng.random() < 0.03:
                    data = data[:rng.randrange(len(data) + 1)]
                call = data, caller, value, time, play
                result = execute(code, storage, *call)
                self.rows.append((name, storage, call, result))
                if result[0] == "returned":
                    self.passed[name] += 1
                    storage = result[3]

    def differ(self, other):
        """The first call that tells another image from the original, or None."""
        for name, storage, call, result in self.rows:
            found = execute(other, storage, *call)
            if found != result:
                return dict(method=name, storage={hex(k): hex(v) for k, v in storage.items()}, data=call[0].hex(), caller=call[1],
                            value=call[2], time=call[3], others=repr(call[4]), expected=[result[0], result[1].hex()], found=[found[0], found[1].hex()])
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("source", type=Path)
    ap.add_argument("--count", type=int, default=24)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--calls", type=int, default=4000, help="calls that compare a proved mutant with the original")
    where = ap.add_mutually_exclusive_group()
    where.add_argument("--loops", action="store_true", help="change instructions inside of loops only")
    where.add_argument("--joins", action="store_true", help="change instructions around joins only, and weaken the hints about them")
    args = ap.parse_args()
    # A rejection that a missing solver may have caused says nothing about the mutant.
    if missing := core.unsolved():
        raise SystemExit(f"core_mutants: {missing}")
    core.tactics("compiled", "core_mutants")
    rng, counts, holes = random.Random(args.seed), Counter(), 0
    with TemporaryDirectory(prefix="hence-mutants-") as tmp:
        package = Path(tmp) / "package"
        report = core.build(args.source.resolve(), package, core.BLOCK)
        whole = core.member(args.source.resolve(), package)
        creation, runtime, hints = whole.creation, whole.runtime, whole.hints
        calls = Calls(package, creation, runtime, args.calls, args.seed, report)
        print(json.dumps({"calls": len(calls.rows), "successful": calls.passed}), flush=True)
        places = (inside(runtime, hints) if args.loops else around(runtime, hints) if args.joins else
                  {pc for pc, *_ in disassemble(runtime)})
        if not places:
            raise SystemExit(f"{args.source.name} has no such instructions")
        offset = hints["creation"]["runtimeOffset"]

        def judge(change):
            pc, _, _, new = change
            image = runtime[:pc] + new + runtime[pc + len(new):]
            init = creation[:offset] + image + creation[offset + len(runtime):]
            answers = []
            for told in stories(hints, args.joins):
                try:
                    core.check(replace(whole, creation=init, runtime=image, hints=told), [], core.BLOCK, True)
                    return image, "proved", ""
                except core.Rejected as exc:
                    answers.append(("rejected", f"{exc.reason}, {exc.open[0]['method']}, {exc.open[0].get('path')}"))
                except RuntimeError as exc:
                    answers.append(("crashed", str(exc)[-200:].replace("\n", " ")))
            return image, *min(answers)
        chosen = changes(runtime, places, rng)[:args.count]
        with ThreadPoolExecutor(args.jobs) as pool:
            for (pc, old, new, _), (image, verdict, why) in zip(chosen, pool.map(judge, chosen)):
                found = calls.differ(image)
                result = verdict if verdict != "proved" else "equal" if found is None else "HOLE"
                if verdict == "rejected" and found is None:
                    result = "rejected, no call differs"
                counts[result] += 1
                holes += result == "HOLE"
                print(f"{pc:5} {old:>14} -> {new:14} {result:26} {why[:110]}", flush=True)
                if result == "HOLE":
                    print(json.dumps(found), flush=True)
    print(json.dumps({"source": args.source.name, "mutants": len(chosen), **counts}))
    return 1 if holes or counts["crashed"] else 0


if __name__ == "__main__":
    sys.exit(main())
