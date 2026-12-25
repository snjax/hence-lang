#!/usr/bin/env python3
"""Compare the EVM model of the certificates with Anvil on random programs.

Usage: test_model.py [--cases N] [--seed N]

Every certificate is about runs of `Hence.World.Execution.LocalCreate.run`. This test draws small
worlds of contracts that call and create each other, sends one transaction to each and compares
status, output, gas, logs, storage, nonces and balances. Half of the cases run again with a gas
limit at the edge of what the first run used. Further cases run each of the 256 opcodes alone on
several stacks. The model must never answer differently. It may refuse an instruction, and such a case compares nothing.
So the test also fails if the model refuses other opcodes than those that docs/trust.md names, or too many random cases.
Needs Anvil and `lake build Hence.World.LocalCreate`.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from backend.core import chain

WORD = 2**256
SENDER, PERSON, NOBODY = 0x5E4DE4, 0xE0A0E0, 0xDEAD0000
KEYS = [0, 1, 2, 3, WORD - 1]
NUMBERS = [0, 1, 2, 3, 31, 32, 33, 255, 256, 257, 2**64, 2**128 - 1, 2**128, 2**160 - 1, 2**255 - 1, 2**255, 2**255 + 1, WORD - 2, WORD - 1]
OFFSETS, SIZES = [0, 1, 31, 32, 33, 64, 100, 700], [0, 0, 1, 31, 32, 33, 64, 200]
PURE = {1: [0x15, 0x19, 0x35], 2: [1, 2, 3, 4, 6, 0x10, 0x11, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1b, 0x1c], 3: [9]}
READS = [0x30, 0x33, 0x34, 0x36, 0x38, 0x3d, 0x42, 0x47, 0x58, 0x59, 0x5a, 0x5b, 0x5f]

# The least part of the random cases that the model has to run.
LEAST = .75
# Every other opcode is outside of the model. docs/trust.md names those that Cancun defines.
INSIDE = {*range(0x05), 0x06, 0x09, *range(0x10, 0x1d), 0x20, 0x30, 0x31, *range(0x33, 0x3a), 0x3b, 0x3d, 0x3e, 0x42, 0x47, *range(0x50, 0x53),
          *range(0x54, 0xa5), 0xf0, 0xf1, 0xf3, 0xf4, 0xfa, 0xfd, 0xfe}

# The model builds the whole memory before it looks at the gas, so an arbitrary offset takes it forever.
MEMORY = {0x20, 0x37, 0x39, 0x3c, 0x3e, 0x51, 0x52, 0x53, 0x5e, *range(0xa0, 0xa5), *range(0xf0, 0x100)}


def push(n, width=None):
    size = width or max(1, (n.bit_length() + 7) // 8)
    return bytes([0x5f + size]) + n.to_bytes(size, "big")


class Program:
    """Random code that mostly has enough on the stack and mostly ends in a result."""
    def __init__(self, rng, people, depth, creates):
        self.r, self.people, self.depth, self.creates = rng, people, depth, creates
        self.code, self.height = b"", 0

    def number(self):
        r = self.r
        return r.choice([r.choice(NUMBERS), r.randrange(40), r.getrandbits(256), r.getrandbits(r.randrange(1, 257))])

    def emit(self, *parts, change=0):
        self.code += b"".join(p if isinstance(p, bytes) else bytes([p]) for p in parts)
        self.height += change

    def need(self, n):
        while self.height < n:
            self.emit(push(self.number()), change=1)

    def area(self):
        return push(self.r.choice(SIZES)), push(self.r.choice(OFFSETS))

    def step(self):
        r = self.r
        kind = r.choices(["pure", "read", "stack", "memory", "storage", "log", "account", "call", "jump", "loop", "create", "odd"],
                         [20, 8, 8, 12, 16, 3, 5, 9 if self.depth else 0, 4, 2, 5 if self.creates else 0, 0.1])[0]
        getattr(self, kind)()

    def pure(self):
        n = self.r.choice([1, 2, 2, 2, 3])
        self.need(n)
        # Compare close numbers as well as arbitrary ones.
        if n == 2 and self.r.random() < 0.3:
            self.emit(0x80, 0x90, change=1)
        self.emit(self.r.choice(PURE[n]), change=1 - n)

    def read(self):
        op = self.r.choice(READS)
        self.emit(op, change=op != 0x5b)

    def stack(self):
        n = self.r.randrange(1, 17) if self.r.random() < 0.2 else self.r.randrange(1, 5)
        kind = self.r.randrange(3)
        self.need(n + (kind == 1))
        self.emit([0x7f, 0x8f, 0][kind] + n if kind < 2 else 0x50, change=[1, 0, -1][kind])

    def memory(self):
        kind = self.r.randrange(7)
        size, offset = self.area()
        if kind == 0:
            self.need(1)
            self.emit(offset, self.r.choice([0x52]), change=-1)
        elif kind == 1:
            self.emit(offset, 0x51, change=1)
        elif kind == 2:
            self.emit(size, offset, 0x20, change=1)
        else:
            source = push(self.r.choice([0, 0, 1, 5, 32, 40, 1000]))
            # RETURNDATACOPY fails beyond the end, so copy just what is there most of the time.
            if kind == 6 and self.r.random() < 0.97:
                size, source = b"\x3d", b"\x5f"
            self.emit(size, source, offset, [0x37, 0x39, 0x5e, 0x3e][kind - 3])

    def storage(self):
        key = push(self.r.choice(KEYS))
        kind = self.r.choice([0, 1, 1, 1, 2, 3])
        if kind in (0, 2):
            self.emit(key, [0x54, 0, 0x5c][kind], change=1)
        else:
            value = push(self.r.choice([0, 0, 1, 2, 7])) if self.r.random() < 0.8 else b""
            if not value:
                self.need(1)
            self.emit(value, key, [0, 0x55, 0, 0x5d][kind], change=0 if value else -1)

    def log(self):
        n = self.r.randrange(5)
        self.need(n)
        self.emit(*self.area(), 0xa0 + n, change=-n)

    def account(self):
        self.emit(push(self.r.choice([*self.people, self.r.randrange(1, 11)])), self.r.choice([0x31, 0x3b]), change=1)

    def call(self):
        r = self.r
        op = r.choice([0xf1, 0xf1, 0xf1, 0xfa, 0xf4])
        out, given = self.area(), self.area()
        # Few calls reach a precompiled contract, which the model refuses.
        to = r.choice(self.people) if r.random() < 0.99 else r.randrange(1, 11)
        value = push(r.choice([0, 0, 1, 2, 10**6, 2**200])) if op == 0xf1 else b""
        gas = r.choice([b"\x5a", b"\x5a", b"\x5a", push(0), push(100), push(2300), push(r.randrange(60000)), push(WORD - 1)])
        self.emit(*out, *given, value, push(to | (r.getrandbits(96) << 160 if r.random() < 0.1 else 0)), gas, op, change=1)

    def jump(self):
        r = self.r
        skipped = bytes(r.choice([0xfe, 0x5b, 0x00, 0x60]) for _ in range(r.randrange(3)))
        conditional = r.random() < 0.6
        if conditional:
            self.need(1)
        if r.random() < 0.01:
            return self.emit(push(r.randrange(400), 2), 0x57 if conditional else 0x56, change=-conditional)
        # The padding must not swallow the destination.
        skipped = skipped.replace(b"\x60", b"\x60\x5b") if r.random() < 0.7 else skipped.replace(b"\x60", b"")
        target = len(self.code) + 4 + len(skipped)
        self.emit(push(target, 2), 0x57 if conditional else 0x56, skipped, 0x5b, change=-conditional)

    def loop(self):
        n = self.r.randrange(1, 6)
        self.emit(push(n))
        head = len(self.code)
        key = push(self.r.choice(KEYS))
        self.emit(0x5b, 0x80, key, self.r.choice([0x55, 0x5d]), push(1), 0x90, 0x03, 0x80, push(head, 2), 0x57, change=1)

    def create(self):
        r = self.r
        child = Program(r, self.people, 0, False)
        for _ in range(r.randrange(6)):
            child.step()
        if r.random() < 0.8:
            code = bytes(r.choice([0x5b, 0x5b, 0xef, 0x60, 0x00]) for _ in range(r.randrange(33))).ljust(32, b"\x5b")
            child.emit(push(int.from_bytes(code, "big"), 32), 0x5f, 0x52)
        child.finish()
        for i in range(0, len(child.code), 32):
            self.emit(push(int.from_bytes(child.code[i:i + 32].ljust(32, b"\0"), "big"), 32), push(i), 0x52)
        value = r.choice([0, 0, 0, 1, 10**6, 2**200])
        size = push(len(child.code)) if r.random() < 0.97 else push(r.choice([0, 49152, 49153]))
        self.emit(size, 0x5f, push(value), 0xf0, change=1)
        if r.random() < 0.5:
            self.emit(0x80, 0x3b, 0x81, 0x31, change=2)

    def odd(self):
        # A PUSH would shift the code behind it and have the same effect as an offset.
        self.emit(self.r.choice([op for op in range(256) if op not in MEMORY and not 0x60 <= op < 0x80]))

    def finish(self):
        r = self.r
        kind = r.choices(["result", "area", "stop", "revert", "invalid", "end"], [50, 15, 10, 15, 2, 5])[0]
        if kind == "result":
            n = min(self.height, 6)
            for i in range(n):
                self.emit(push(0x400 + 32 * i), 0x52)
            self.emit(push(0x400 + 32 * n), 0x5f, r.choice([0xf3, 0xf3, 0xf3, 0xfd]))
        elif kind != "end":
            self.emit(*self.area(), {"area": 0xf3, "stop": 0x00, "revert": 0xfd, "invalid": 0xfe}[kind])


def world(rng, base):
    """Three contracts at new addresses and a transaction to the first one."""
    places = [base + i for i in range(3)]
    people = [*places, *places, SENDER, PERSON, NOBODY + base]
    accounts = []
    for i, a in enumerate(places):
        p = Program(rng, people, 1, i == 0 and rng.random() < 0.5)
        for _ in range(rng.choice([3, 8, 20, 40])):
            p.step()
        p.finish()
        accounts.append(dict(address=a, balance=rng.choice([0, 1, 10**6, 10**18]), nonce=rng.choice([1, 1, 2, 127, 128, 255, 256, 65536]),
                             code=p.code.hex(), storage=[[k, rng.choice([1, 2, 7, WORD - 1])] for k in KEYS if rng.random() < 0.5]))
    data = bytes(rng.randrange(256) * (rng.random() < 0.7) for _ in range(rng.choice([0, 4, 36, 100])))
    gas = rng.choice([500, 30_000, 100_000, 400_000, 400_000, *[2_000_000] * 12]) + rng.randrange(500)
    return dict(accounts=accounts, to=base, value=rng.choice([0, 0, 1, 12345]), data=data.hex(), gas=gas, keys=KEYS)


STACKS = ([1, 2, 3, 4, 5, 6, 7, 8], [0] * 8, [32, 0, 64, 0, 32, 0, 0, 0], [WORD - 1, 3, 7, 1, 1, 0, 0, 0], [2**255, WORD - 1, 5, 9, 0, 0, 0, 0],
          [3, WORD - 5, WORD - 2, 0, 0, 0, 0, 0], [100, PERSON, 1, 0, 0, 0, 0, 0])


def single(rng, base, op, stack):
    """One opcode on this stack, its first word on top. The words behind it are the result."""
    p = Program(rng, [], 0, False)
    # Some of the largest instructions take 17 words.
    for n in [*range(20, 40), *reversed(stack)]:
        p.emit(push(n), change=1)
    # The padding is the operand of a PUSH.
    p.emit(op, bytes([0x5b]) * 32)
    for i in range(12):
        p.emit(push(0x400 + 32 * i), 0x52)
    p.emit(push(0x400 + 32 * 12), 0x5f, 0xf3)
    accounts = [dict(address=base, balance=10**6, nonce=1, code=p.code.hex(), storage=[[1, 7]])]
    return dict(accounts=accounts, to=base, value=1, data="01020304" + "00" * 32, gas=2_000_000, keys=KEYS)


def intrinsic(case):
    return 21000 + sum(16 if b else 4 for b in bytes.fromhex(case["data"]))


def floor(case):
    """The least price of a transaction from Prague on. Cancun has none, but see `charges_floor` in backend/core/chain.py."""
    return 21000 + 10 * sum(4 if b else 1 for b in bytes.fromhex(case["data"]))


def texts(x):
    """Lean reads numbers as text."""
    if isinstance(x, dict):
        return {k: texts(v) for k, v in x.items()}
    return [texts(v) for v in x] if isinstance(x, list) else str(x)


def model(cases, others):
    lines = "".join(json.dumps(texts({**c, "accounts": c["accounts"] + others, "from": SENDER,
                                      "warm": [SENDER, c["to"], 0, *range(1, 11)]})) + "\n" for c in cases)
    run = subprocess.run(["lake", "env", "lean", "--run", str(Path(__file__).with_name("run.lean"))], cwd=ROOT, input=lines,
                         capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stderr or run.stdout)
    return [json.loads(x) for x in run.stdout.splitlines()]


def client(node, case):
    """The same transaction on Anvil, in the form of the model's answer."""
    word = "0x{:064x}".format
    node.many([x for a in case["accounts"] for x in (
        ("anvil_setCode", chain.address(a["address"]), "0x" + a["code"]), ("anvil_setNonce", chain.address(a["address"]), hex(a["nonce"])),
        ("anvil_setBalance", chain.address(a["address"]), hex(a["balance"])),
        *(("anvil_setStorageAt", chain.address(a["address"]), hex(k), word(v)) for k, v in a["storage"]))])
    node.rpc("evm_setNextBlockTimestamp", hex(case["time"]))
    tx = {"from": chain.address(SENDER), "to": chain.address(case["to"]), "data": "0x" + case["data"], "value": hex(case["value"]),
          "gas": hex(case["gas"] + intrinsic(case)), "gasPrice": "0x0"}
    receipt = node.receipt(node.rpc("eth_sendTransaction", tx))
    trace = node.rpc("debug_traceTransaction", receipt["transactionHash"], {"disableStorage": True, "disableStack": True, "disableMemory": True})
    places = [a["address"] for a in case["accounts"]]
    got = iter(node.many([x for a in places for x in (("eth_getBalance", chain.address(a), "latest"),
        ("eth_getTransactionCount", chain.address(a), "latest"), *(("eth_getStorageAt", chain.address(a), word(k), "latest") for k in KEYS))]))
    return dict(status=int(receipt["status"], 16), used=int(receipt["gasUsed"], 16), data=trace["returnValue"].removeprefix("0x"),
                logs=[dict(address=str(int(x["address"], 16)), topics=[str(int(t, 16)) for t in x["topics"]], data=x["data"][2:])
                      for x in receipt["logs"]],
                accounts=[dict(balance=str(int(next(got), 16)), nonce=str(int(next(got), 16)), storage=[str(int(next(got), 16)) for _ in KEYS])
                          for _ in places])


def settled(case, answer, floored):
    """The answer of the model as the receipt states it."""
    ok, limit = answer["exit"] == "returned", case["gas"] + intrinsic(case)
    used = limit - int(answer["left"])
    accounts = answer["accounts"][:len(case["accounts"])]
    if not ok:
        # The frame starts after the payment, so a failure does not undo it. The transaction does.
        accounts[0]["balance"] = str(int(accounts[0]["balance"]) - case["value"])
    return dict(status=int(ok), used=max(floor(case) if floored else 0, used - min(used // 5, int(answer["refund"]))), data=answer["data"],
                logs=answer["logs"], accounts=accounts)


def little(ends, accepted):
    """Why the runs say too little about the model: how the random cases ended, and the opcodes that it ran."""
    compared, names = sum(x != "unsupported" for x in ends), lambda ops: " ".join(f"{op:02x}" for op in sorted(ops))
    print(f"{compared} of {len(ends)} random cases compared, refused opcodes: {names(set(range(256)) - accepted)}")
    return [text for text, bad in (
        (f"the model refuses too many of the random cases, {len(ends) - compared} of {len(ends)}", compared < LEAST * len(ends)),
        (f"the model refuses opcodes that it should know: {names(INSIDE - accepted)}", INSIDE - accepted),
        (f"the model knows more opcodes than docs/trust.md says: {names(accepted - INSIDE)}", accepted - INSIDE)) if bad]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--cases", type=int, default=2000)
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    rng, tally, wrong = random.Random(args.seed), Counter(), 0
    others = [dict(address=a, balance=b, nonce=0, code="", storage=[]) for a, b in ((SENDER, 10**24), (PERSON, 5))]
    cases = [world(rng, 0x10000000 + 16 * i) for i in range(args.cases)]
    alone = [(op, stack) for op in range(256) for stack in STACKS]
    # An arbitrary offset in memory takes the model forever, see `odd`.
    alone = [(op, stack) for op, stack in alone if max(stack[:7]) < 1000 or op not in MEMORY]
    cases += [single(rng, 0x20000000 + 16 * i, op, stack) for i, (op, stack) in enumerate(alone)]
    cases = [dict(c, time=chain.START + 1000 + i) for i, c in enumerate(cases)]
    first = model(cases, others)
    for i, (case, answer) in enumerate(zip(cases, first)):
        if i < args.cases and i % 2 and answer["exit"] not in ("unsupported", "exception"):
            case["gas"] = max(floor(case) - intrinsic(case), case["gas"] - int(answer["left"]) + rng.choice([-1, 0, 1, rng.randrange(3000)]))
    answers = model(cases, others)
    with chain.anvil() as node:
        node.many([x for a in others for x in (("anvil_setBalance", chain.address(a["address"]), hex(a["balance"])),
                                               ("anvil_impersonateAccount", chain.address(a["address"])))])
        floored = node.charges_floor
        for case, answer in zip(cases, answers):
            tally[answer["exit"]] += 1
            if answer["exit"] == "unsupported":
                continue
            node.many([("anvil_setBalance", chain.address(a["address"]), hex(a["balance"])) for a in others])
            got, want = client(node, case), settled(case, answer, floored)
            if got != want:
                wrong += 1
                print("DIFFERENT", json.dumps(case))
                for k in got:
                    if got[k] != want[k]:
                        print(f"  {k}: Anvil {got[k]}\n  {' ' * len(k)}  model {want[k]}")
    print(f"{len(cases)} cases, {wrong} different:", ", ".join(f"{n} {k}" for k, n in tally.most_common()))
    faults = little([x["exit"] for x in answers[:args.cases]], {op for (op, _), x in zip(alone, answers[args.cases:]) if x["exit"] != "unsupported"})
    for line in faults:
        print(line)
    return bool(wrong or faults)


if __name__ == "__main__":
    raise SystemExit(main())
