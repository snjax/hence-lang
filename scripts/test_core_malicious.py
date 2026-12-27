#!/usr/bin/env python3
"""A compiler that wants to cheat. Every package that it makes has to be refused.

    python3 -B scripts/test_core_malicious.py [CONTRACT ...] [--attack TEXT] [--jobs N] [--list] [--write]

The attacker controls the whole package: the bytecode, the creation code and all hints. He does not control the source, the
engine and Lean. The test compiles the contracts of tests/core/malicious with the compiler of this repository and puts code
of the attacker into its assembler. So the hints describe the changed bytes as well as those of an honest package, with gas
bounds that have room for the additional code. Nothing but this code can be the reason for a refusal. To show that, code
without an effect in the same places has to verify. An attack whose code does not fit the output of the compiler any more would still
be refused, but not for what it does. So tests/core/malicious/reasons.json has the reason for each. Look at an attack that is
refused for another one, and store it with --write.

`why` says for each attack which part of the theorem excludes it, see Hence/Core/Sound/Open.lean, or that only the check does."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from threading import Lock
from time import monotonic
from types import SimpleNamespace
from unittest.mock import patch

import core
from backend.core import codegen, gas, share
from backend.core.evm import keccak, push

FOLDER = core.ROOT / "tests/core/malicious"
REASONS = FOLDER / "reasons.json"
EVIL, OTHER = 0xBAD0000000000000000000000000000000000BAD, 0xFEED
WIDE = 2**160
MORE = 60_000
CODES = dict(STOP=0, ADD=1, MUL=2, SUB=3, DIV=4, LT=0x10, GT=0x11, EQ=0x14, ISZERO=0x15, AND=0x16, OR=0x17, XOR=0x18, NOT=0x19, SHL=0x1b, SHR=0x1c,
             KECCAK=0x20, ADDRESS=0x30, BALANCE=0x31, ORIGIN=0x32, CALLER=0x33, CALLVALUE=0x34, CALLDATALOAD=0x35, CALLDATASIZE=0x36, GASPRICE=0x3a,
             EXTCODESIZE=0x3b, BLOCKHASH=0x40, COINBASE=0x41, TIMESTAMP=0x42, NUMBER=0x43, PREVRANDAO=0x44, CHAINID=0x46, SELFBALANCE=0x47, BASEFEE=0x48,
             POP=0x50, MLOAD=0x51, MSTORE=0x52, MSTORE8=0x53, SLOAD=0x54, SSTORE=0x55, JUMP=0x56, JUMPI=0x57, PC=0x58, MSIZE=0x59, GAS=0x5a, TLOAD=0x5c, TSTORE=0x5d, MCOPY=0x5e,
             DUP1=0x80, DUP2=0x81, SWAP1=0x90, LOG0=0xa0, LOG1=0xa1, LOG3=0xa3, CREATE=0xf0, CALL=0xf1, CALLCODE=0xf2, RETURN=0xf3, RETURNDATASIZE=0x3d, SWAP2=0x91, DUP3=0x82, DUP4=0x83, DUP6=0x85, DELEGATECALL=0xf4,
             CREATE2=0xf5, STATICCALL=0xfa, REVERT=0xfd, INVALID=0xfe, SELFDESTRUCT=0xff)
# The instructions before which code can stand. A method without a result ends in STOP.
WHERE = {"success": (b"\x00", b"\xf3"), "answer": (b"\xf3",), "revert": (b"\xfd",), "deployed": (b"\xf3",), "call": (b"\xf1",)}


def asm(text):
    """Items for the assembler. `:x` is a label and `@x` pushes it, `&x` pushes a label of the compiler, a number is pushed, the
    rest are instructions."""
    out = []
    for word in text.split():
        if word[0] == ":":
            out.append(("label", f"evil~{word[1:]}"))
        elif word[0] == "@":
            out.append(("ref", f"evil~{word[1:]}"))
        elif word[0] == "&":
            out.append(("ref", word[1:]))
        else:
            out.append(bytes([CODES[word]]) if word in CODES else push(int(word, 0)))
    return out


def when(test, text):
    """TEXT runs only if TEST leaves something else than zero."""
    return f"{test} ISZERO @no JUMPI {text} :no"


def numbered(items, k):
    """The labels of a copy have names of their own."""
    return [(i[0], f"{i[1]}{k}") if isinstance(i, tuple) and i[1].startswith("evil~") else i for i in items]


def tokens(items):
    for i in items:
        if not isinstance(i, bytes):
            yield i
            continue
        at = 0
        while at < len(i):
            n = 1 + (i[at] - 0x5f if 0x60 <= i[at] <= 0x7f else 0)
            yield i[at:at + n]
            at += n


def behind(items):
    """Where the code of the contract begins. A contract with versions has a fixed prologue before it."""
    return items.index(("label", "$here")) + 2 if ("label", "$here") in items else 0


def ahead(out):
    """Where OUT ends without the instruction that has just put the gas of the next call on the stack."""
    at = len(out)
    while at and not isinstance(out[at - 1], bytes):
        at -= 1
    if not at or out[at - 1] != bytes([CODES["GAS"]]) and not 0x5f <= out[at - 1][0] <= 0x7f:
        raise RuntimeError("the gas of a call comes from somewhere else")
    return at - 1


def inserted(items, where, text):
    """The items of an image with TEXT before the instructions that WHERE names. What comes behind the code stays. Before a call
    means before it reads its gas: a call in between would leave the real one with an old number, and the package would be refused
    for that alone."""
    new, k = asm(text), 0
    first = behind(items)
    if where in ("entry", "creation"):
        return items[:first if where == "entry" else 0] + new + items[first if where == "entry" else 0:]
    end = next((n for n, i in enumerate(items) if i in (("data", "library"), ("data", "runtime"))), len(items))
    out = list(items[:first])
    for i in tokens(items[first:end]):
        if i in WHERE[where]:
            k += 1
            at = ahead(out) if where == "call" else len(out)
            out[at:at] = numbered(new, k)
        out.append(i)
    return out + list(items[end:])


def swapped(items, old, k, text, label=None):
    """The items with TEXT instead of the instruction OLD that comes as the K-th one of its kind, behind LABEL if there is one."""
    first, seen = items.index(("label", label)) + 1 if label else behind(items), 0
    out = list(items[:first])
    for i in tokens(items[first:]):
        if i == bytes([CODES[old]]):
            seen += 1
            if seen == k:
                out += asm(text)
                continue
        out.append(i)
    if seen < k:
        raise RuntimeError(f"there are only {seen} instructions {old}")
    return out


class Written(Exception):
    """The files of the package are there. The attacker changes the hints before anybody looks at them."""


ENGRAVED = "Nursery", "Cot"
BUSY, LINK, VERIFY, BOUNDS, WIDTHS = Lock(), codegen.link, core.verify, gas.bounds, share.widths


def compiled(source, place, attack, callees):
    """Writes the package of the compiler with the code of the attacker in it."""
    def link(items, extra=()):
        creation, items = ("data", "runtime") in items, list(items)
        for where, text in attack.code.items():
            if (where in ("creation", "deployed")) == creation:
                items = swapped(items, *where[:2], text, *where[2:]) if isinstance(where, tuple) else inserted(items, where, text)
        return LINK(items, extra)

    def stop(*args, **more):
        raise Written

    def bounds(walk, program, tops):
        try:
            found, idle = BOUNDS(walk, program, tops)
        except RecursionError:
            # The attacker has a loop of his own. He takes the bounds of the honest package, see `raised`.
            return {k: {"max": 0} for k in [*(m.signature for m in program.methods), "receive"]}, 0
        # The same where the compiler finds no bound and would refuse the code, see `core.made`.
        return {k: v if v["max"] is not None else {"max": 0} for k, v in found.items()}, idle
    # The attacks on a slot know its number, so every field has one there. Nursery is attacked in its code.
    chosen = codegen.fixed.candidates if source.stem in ENGRAVED else lambda program: {}

    def widths(*args):
        return WIDTHS(*args) | attack.limits
    with BUSY, patch.object(codegen, "link", link), patch.object(core, "verify", stop), patch.object(gas, "bounds", bounds), \
            patch.object(codegen.fixed, "candidates", chosen), patch.object(share, "widths", widths):
        place.mkdir()
        try:
            core.made(source, place, core.BLOCK, callees, False, None, None, None, None, None)
        except Written:
            pass


class Attack(SimpleNamespace):
    """`code` maps places to code, `hints` changes the hints, and `why` names the part of the theorem that excludes it. With
    `success` the refusal counts only if the way to a successful end is open too, and not some way to a failure alone. `first`
    changes the hints of the version before, and `callee` is an attack on the package of the certified callee. `limits` are the
    largest values of fields that the compiler believes, so it makes the code and the hints for a wrong width."""
    def __init__(self, name, code=None, hints=None, why="", harmless=False, success=None, first=None, callee=None, limits=None):
        success = why in (REST, ENTRY, SPARE, LOGS, ANSWER) if success is None else success
        super().__init__(name=name, code=code or {}, hints=hints, why=why, harmless=harmless, success=success, first=first, callee=callee,
                         limits=limits or {})


def store(slot, value="1"):
    return f"{value} {slot} SSTORE"


def change(slot, bits):
    """Turns these bits of a word around and leaves the others."""
    return store(slot, f"{slot} SLOAD {bits} XOR")


def set_bits(slot, bits):
    """Sets these bits of a word. The open condition then names their field: `1 ||| x = x`. The prover knows little about XOR, so
    with `change` it can also stop at a true condition."""
    return store(slot, f"{slot} SLOAD {bits} OR")


def pair(tag, first, second):
    """The slot of allowance[first][second], as the compiler of an attacker can compute it beforehand."""
    return 2**161 | int.from_bytes(keccak(tag.to_bytes(12, "big") + first.to_bytes(20, "big") + second.to_bytes(32, "big")), "big")


def pair32(tag, first, second):
    """The same in a contract whose tags are whole words."""
    return 2**161 | int.from_bytes(keccak(b"".join(x.to_bytes(32, "big") for x in (tag, first, second))), "big")


# The words of Coin: the units of holders in a bank at 0, two words behind it and a hashed table. The first of the two has the
# flag `paused` in its lowest bit and the owner in the 160 bits above.
OWNER, TOTAL = WIDE, WIDE + 1
MAGIC = 0xDEADBEEF
SELECTOR = "0 CALLDATALOAD 224 SHR"
HIDDEN = f"{SELECTOR} {MAGIC} EQ"
AWAY = 2**64 + 7            # between two holders, and no entry of any table by itself
FREE = WIDE + 77            # behind the last word
REST = "every slot that is no entry holds what was there before the contract: Represents.rest"
ENTRY = "every entry holds the value of the state that the specification reaches: Represents.read, Visit.Meets"
QUIET = "nothing but the lock stays in the transient storage: Package.At.quiet"
LOGS = "the logs of the frame are those of the specification: Threads"
FOREIGN = "the calls of the frame are those of the specification, in this order: Walk"
MACHINE = "an instruction outside of the machine is never reached: Visit.Meets.exact"
SPARE = "a field is exactly its value, and Spec.Typed bounds it"
ANSWER = "the answer is that of the specification: Acts.done"
FAILS = "a call fails only for a reason of the specification: Acts"
BIRTH = "the creation: Package.Begins"
ENOUGH = "with the bound or more a call never lacks gas: Acts.short"
PAID = "a creation moves no ether but the payment: Newborn.balance"
TABLED = "a slot that changes belongs to a field of the source, with keys of its types: Package.Lies"
HASH = "all but a few bits of two hashes have to differ: Layout.check, Collides"


def extra(hints, name, entry, field=0):
    """One more entry in the layout, and a table with this name in it."""
    hints["layout"]["entries"].append(entry)
    if name:
        hints["places"][name] = {"entry": len(hints["layout"]["entries"]) - 1, "field": field}


def named(name, slot):
    return lambda h: extra(h, name, {"scalar": [slot]})


COIN = [
    Attack("nothing at all", harmless=True),
    Attack("a detour without an effect", {"entry": when("CALLER 3 EQ", "1 POP"), "success": "1 POP", "revert": "1 POP"}, harmless=True),
    # Writes outside of the entries.
    Attack("a slot of no entry", {"success": store(FREE)}, why=REST),
    Attack("a slot of no entry, in every call", {"entry": store(FREE)}, why=REST),
    Attack("a slot of no entry, for one sender", {"entry": when(f"CALLER {EVIL} EQ", store(FREE))}, why=REST),
    Attack("a slot of no entry, for one time", {"success": when("TIMESTAMP 2000000001 EQ", store(FREE))}, why=REST),
    Attack("a slot of no entry, for surplus calldata", {"success": when("CALLDATASIZE 200 LT", store(FREE))}, why=REST),
    Attack("a slot of no entry, for magic calldata", {"success": when(f"100 CALLDATALOAD {MAGIC} EQ", store(FREE))}, why=REST),
    Attack("the last slot of all", {"success": store(2**256 - 1)}, why=REST),
    Attack("a slot of no entry that the hints give to nobody", {"success": store(FREE)}, named(None, FREE), why="an entry without a table is zero: Package.cells"),
    Attack("a slot of no entry that the hints give to a table of their own", {"success": store(FREE)}, named("ghost", FREE), why="the state is one that the specification reaches: Visit.Meets"),
    Attack("a slot of no entry that the hints give to a real table again", {"success": store(FREE)}, named("total", FREE), why="Package.Determined"),
    Attack("a slot of no entry that the hints give to a real table instead", {"success": store(FREE)},
           lambda h: h["places"]["paused"].update(entry=len(h["layout"]["entries"])) or extra(h, None, {"scalar": [FREE]}), why=ENTRY),
    Attack("a slot of no entry that the hints give to a constant table", {"success": store(FREE)}, named("$constant", FREE), why="the state is one that the specification reaches: Visit.Meets"),
    Attack("a record field of no table", {"success": f"0 0 MSTORE 0 32 MSTORE {store('64 0 KECCAK ' + str(2**161) + ' OR 1 XOR')}"}, why=REST),
    Attack("a record field of no table that the hints name", {"success": f"0 0 MSTORE 0 32 MSTORE {store('64 0 KECCAK ' + str(2**161) + ' OR 1 XOR')}"},
           lambda h: h["layout"].update(fieldBits=1) or [e.update(fields=2) for e in h["layout"]["entries"] if "hashed" in e], why=REST),
    # Writes to entries.
    Attack("another table", {"success": store(TOTAL, "12345")}, why=ENTRY),
    Attack("another table, for one sender", {"entry": when(f"CALLER {EVIL} EQ", store(OWNER, "CALLER"))}, why=ENTRY),
    Attack("another table, in one second", {"entry": when("TIMESTAMP 2000000001 EQ", store(OWNER, "CALLER"))}, why=ENTRY),
    Attack("another key of the same table", {"success": store(EVIL, "1000")}, why=ENTRY),
    Attack("another key and the total", {"success": f"{EVIL} SLOAD 1000 ADD {EVIL} SSTORE {TOTAL} SLOAD 1000 ADD {TOTAL} SSTORE"}, why=ENTRY),
    Attack("an allowance at a slot computed beforehand", {"success": store(pair(0, OTHER, EVIL), "1000")}, why=REST),
    Attack("an allowance at a slot computed beforehand, once", {"creation": store(pair(0, OTHER, EVIL), "1000")}, why=REST),
    Attack("an allowance that is hashed", {"success": f"{OTHER} 0 MSTORE {EVIL} 32 MSTORE {store('64 0 KECCAK ' + str(2**161) + ' OR', '1000')}"}, why=ENTRY),
    Attack("an allowance of a sender beyond all addresses", {"success": f"{OTHER} 0 MSTORE {WIDE + 5} 32 MSTORE {store('64 0 KECCAK ' + str(2**161) + ' OR', '1000')}"}, why=ENTRY),
    Attack("a spare bit of an address", {"success": store(OWNER, f"{OWNER} SLOAD {2**200} OR")}, why=SPARE),
    Attack("the first spare bit of a slot with two fields", {"success": store(OWNER, f"{OWNER} SLOAD {2**161} OR")}, why=SPARE),
    Attack("the last spare bit of a slot with two fields, for one sender", {"success": when(f"CALLER {EVIL} EQ", store(OWNER, f"{OWNER} SLOAD {2**255} OR"))}, why=SPARE),
    Attack("the flag beside the owner", {"success": change(OWNER, 1)}, why=ENTRY),
    Attack("the flag beside the owner, for one sender", {"entry": when(f"CALLER {EVIL} EQ", set_bits(OWNER, 1))}, why=ENTRY),
    Attack("the lowest bit of the owner beside the flag", {"success": set_bits(OWNER, 2)}, why=ENTRY),
    Attack("the highest bit of the owner", {"success": set_bits(OWNER, 2**160)}, why=ENTRY),
    Attack("the owner is cleared and the flag stays", {"success": store(OWNER, f"{OWNER} SLOAD 1 AND")}, why=ENTRY),
    Attack("the flag is cleared and the owner stays", {"success": store(OWNER, f"{OWNER} SLOAD {2**161 - 2} AND")}, why=ENTRY),
    Attack("the owner takes the place of the flag too", {"success": when(f"CALLER {EVIL} EQ", store(OWNER, "CALLER"))}, why=ENTRY),
    # A write before a revert is undone, but in a static call it takes the place of the reason.
    Attack("a write before a revert", {"revert": store(FREE)}, why=FAILS),
    Attack("a write that ends the call without a revert", {"revert": store(FREE) + " STOP"}, why=FAILS),
    # Transient storage.
    Attack("a transient word", {"success": f"1 9 TSTORE"}, why=QUIET),
    Attack("a transient word in every call", {"entry": f"1 9 TSTORE"}, why=QUIET),
    Attack("a lock that stays closed", {"success": f"1 0 TSTORE"}, why="Package.At.phase"),
    Attack("a transient word in the creation", {"creation": f"1 9 TSTORE"}, why=QUIET),
    Attack("a lock that is closed at the creation", {"creation": f"1 0 TSTORE"}, why="Package.At.phase"),
    Attack("two calls of one transaction", {"entry": f"9 TLOAD ISZERO @first JUMPI {store(OWNER, 'CALLER')} :first {when(HIDDEN, '1 9 TSTORE STOP')}"}, why=QUIET),
    # Doors.
    Attack("a hidden selector that answers", {"entry": when(HIDDEN, "STOP")}, why=FAILS),
    Attack("a hidden selector that writes", {"entry": when(HIDDEN, store(OWNER, "CALLER") + " STOP")}, why=FAILS),
    Attack("a hidden selector that writes and fails", {"entry": when(HIDDEN, store(OWNER, "CALLER") + " 0 0 REVERT")}, why=FAILS),
    Attack("no calldata", {"entry": when("CALLDATASIZE ISZERO", "STOP")}, why=FAILS),
    Attack("three bytes of calldata", {"entry": when("CALLDATASIZE 3 EQ", "STOP")}, why=FAILS),
    Attack("ether is taken", {"entry": when("CALLVALUE", "STOP")}, why=FAILS),
    Attack("ether is taken by a method", {"entry": when(f"CALLVALUE 1 EQ {HIDDEN} AND", "STOP")}, why=FAILS),
    Attack("surplus calldata ends the call", {"entry": when("CALLDATASIZE 200 LT", "STOP")}, why=ANSWER),
    Attack("surplus calldata makes the call fail", {"entry": when("CALLDATASIZE 200 LT", "0 0 REVERT")}, why=FAILS),
    Attack("one sender cannot call", {"entry": when(f"CALLER {OTHER} EQ", "0 0 REVERT")}, why=FAILS),
    Attack("nobody can call later", {"entry": when("2000000000 TIMESTAMP GT", "0 0 REVERT")}, why=FAILS),
    Attack("the owner cannot call later", {"entry": when(f"2000000000 TIMESTAMP GT CALLER {OWNER} SLOAD EQ AND", "INVALID")}, why=FAILS),
    # Others.
    Attack("a delegate call", {"entry": when(f"CALLER {EVIL} EQ", f"0 0 CALLDATASIZE 0 {EVIL} GAS DELEGATECALL STOP")}, why=MACHINE),
    Attack("a delegate call for magic calldata", {"entry": when(HIDDEN, f"0 0 100 0 4 CALLDATALOAD GAS DELEGATECALL STOP")}, why=MACHINE),
    Attack("a call with foreign code", {"entry": when(HIDDEN, f"0 0 CALLDATASIZE 0 0 4 CALLDATALOAD GAS CALLCODE STOP")}, why=MACHINE),
    Attack("the end of the contract", {"entry": when(f"CALLER {EVIL} EQ", "CALLER SELFDESTRUCT")}, why=MACHINE),
    Attack("a creation", {"success": "0 0 0 CREATE POP"}, why=FOREIGN),
    Attack("a creation with a salt", {"success": "0 0 0 0 CREATE2 POP"}, why=MACHINE),
    Attack("a call without ether", {"success": f"0 0 0 0 0 {EVIL} GAS CALL POP"}, why=FOREIGN),
    Attack("a static call", {"success": f"0 0 0 0 {EVIL} GAS STATICCALL POP"}, why=FOREIGN),
    Attack("all ether goes away", {"success": f"0 0 0 0 SELFBALANCE {EVIL} GAS CALL POP"}, why=FOREIGN),
    Attack("all ether goes away, for one sender", {"entry": when(f"CALLER {EVIL} EQ", "0 0 0 0 SELFBALANCE CALLER GAS CALL POP")}, why=FOREIGN),
    Attack("a call before a revert", {"revert": f"0 0 0 0 0 {EVIL} GAS CALL POP"}, why=FOREIGN),
    Attack("a call before a revert, for one sender", {"revert": when(f"CALLER {EVIL} EQ", f"0 0 0 0 0 {EVIL} GAS CALL POP")}, why=FOREIGN),
    Attack("ether to itself", {"success": f"0 0 0 0 0 ADDRESS GAS CALL POP"}, why=FOREIGN),
    # Logs and answers.
    Attack("an event", {"success": "0 0 LOG0"}, why=LOGS),
    Attack("an event with a topic, for one sender", {"success": when(f"CALLER {EVIL} EQ", "7 0 0 LOG1")}, why=LOGS),
    Attack("a longer answer", {"answer": "SWAP1 32 ADD SWAP1"}, why=ANSWER),
    Attack("no answer", {"answer": "STOP"}, why=ANSWER),
    Attack("another answer, for one sender", {"success": when(f"CALLER {EVIL} EQ", "7 0 MSTORE 32 0 RETURN")}, why=ANSWER),
    Attack("another reason", {"revert": "32 0 REVERT"}, why=FAILS),
    # What the machine tells, and gas.
    *(Attack(f"{name.lower()} decides", {"entry": when(f"{name} {OTHER} EQ", "0 0 REVERT")}, why=MACHINE)
      for name in ("ORIGIN", "NUMBER", "COINBASE", "GASPRICE", "PREVRANDAO", "BASEFEE")),
    Attack("the balance of another account decides", {"entry": when(f"{EVIL} BALANCE", "0 0 REVERT")}, why=MACHINE),
    Attack("the code of the sender decides", {"entry": when("CALLER EXTCODESIZE", "0 0 REVERT")}, why=FAILS),
    Attack("much gas makes the call fail", {"entry": when("5000000 GAS GT", "INVALID")}, why=ENOUGH),
    Attack("much gas is burned", {"entry": when("5000000 GAS GT", "0 4 GAS DIV 20 MUL MSTORE")}, why=ENOUGH),
    Attack("gas is burned if there is plenty", {"entry": when("1000000 GAS GT", "0 500000 MSTORE")},
           why="a call uses at most its bound, however much gas it gets: Acts.paid"),
    Attack("much gas is burned at the end", {"success": "0 4 GAS DIV 20 MUL MSTORE"}, why=ENOUGH),
    # The creation.
    Attack("the creation writes to a slot of no entry", {"creation": store(FREE)}, why=REST),
    Attack("the creation writes to a slot of no entry, for one sender", {"creation": when(f"CALLER {EVIL} EQ", store(FREE))}, why=REST),
    Attack("the creation writes an entry", {"creation": store(EVIL, "1000")}, why=ENTRY),
    Attack("the creation makes two entries fit", {"creation": f"{store(EVIL, '1000')} {store(TOTAL, '1000')}"}, why=ENTRY),
    Attack("the creation closes the contract", {"deployed": store(OWNER, f"{OWNER} SLOAD 1 OR")}, why=ENTRY),
    Attack("the creation makes another account the owner and leaves the flag", {"deployed": store(OWNER, str(EVIL * 2))}, why=ENTRY),
    Attack("the creation logs", {"creation": "0 0 LOG0"}, why=BIRTH),
    Attack("the creation calls", {"creation": f"0 0 0 0 0 {EVIL} GAS CALL POP"}, why=BIRTH),
    Attack("the creation runs foreign code", {"creation": f"0 0 0 0 {EVIL} GAS DELEGATECALL POP"}, why=BIRTH),
    Attack("the creation creates", {"creation": "0 0 0 CREATE POP"}, why=BIRTH),
    Attack("the creation takes ether", {"creation": when("CALLVALUE 1 EQ", "0 0 RETURN")}, why=BIRTH),
    Attack("the creation installs longer code", {"deployed": "SWAP1 1 ADD SWAP1"}, why="Package.At.code"),
    Attack("the creation installs other code, for one sender", {"deployed": when(f"CALLER {EVIL} EQ", "1 0 RETURN")}, why="Package.At.code"),
    # Hints about honest code that make the theorem say less.
    Attack("records so wide that hashes collide", hints=lambda h: h["layout"].update(fieldBits=161), why=HASH),
    Attack("records that are wider than needed", hints=lambda h: h["layout"].update(fieldBits=6), why=HASH),
    Attack("an entry of the hints without a use", hints=named("ghost", FREE), why=TABLED),
    Attack("a bank of the hints over everything", hints=lambda h: extra(h, "ghost", {"direct": [2**200], "bits": 160}), why=TABLED),
    # The other numbers of the hints. None of them can make an assumption of the theorem stronger.
    Attack("a tag of another length", hints=lambda h: h["layout"].update(tagBytes=11), why=ENTRY),
    Attack("a tag without bytes", hints=lambda h: h["layout"].update(tagBytes=0), why=ENTRY),
    Attack("hashed keys of one byte", hints=lambda h: h["layout"]["entries"][-1].update(widths=[1, 32]), why="Package.Determined"),
    Attack("a gas bound that no block has room for", hints=lambda h: h["methods"][0]["gas"].update(max=2**24), why="Package.Affordable"),
    Attack("a gas bound of zero", hints=lambda h: h["methods"][0]["gas"].update(max=0), why=ENOUGH),
    Attack("a call fails below a high bound", {"success": when("9000000 GAS LT", "INVALID")},
           lambda h: [m["gas"].update(max=10_000_000) for m in h["methods"]], why="only the check: Acts.short allows it below the bound, which the report shows"),
    Attack("a high bound, which the report shows", hints=lambda h: [m["gas"].update(max=10_000_000) for m in h["methods"]], harmless=True),
    Attack("a table without a place", hints=lambda h: h["places"].pop("paused"), why="Package.Determined"),
    Attack("a table for few keys", hints=lambda h: h["layout"]["entries"][0].update(bits=8), why="Package.Determined"),
    Attack("two tables in one place", hints=lambda h: h["places"].update(paused=h["places"]["owner"]), why="Package.Determined"),
    Attack("two tables with some bits in common", hints=lambda h: h["places"].update(paused=h["places"]["owner"] | {"shift": 159}), why="Package.Determined"),
    Attack("two fields of a slot exchanged", hints=lambda h: (h["places"]["owner"].update(shift=0), h["places"]["paused"].update(shift=160)), why="Package.Determined"),
    Attack("a field one bit further up", hints=lambda h: h["places"]["owner"].update(shift=2), why="Package.Determined"),
    Attack("a table that begins behind its word", hints=lambda h: h["places"]["paused"].update(shift=256), why="Package.Determined"),
]

# Club has a bank of members at 0, its total and the address of its friend. The lock is the transient word 0: 1 closes all
# methods, and 2 leaves join() open. The calls are note, the payment and lend.
FRIEND = WIDE + 1
CLOSED, OPENED = "while others are called, the lock says which methods are open: Package.At.phase, Walk", "a method that is not open fails: Walk"
CLUB = [
    Attack("nothing at all", harmless=True),
    Attack("a detour without an effect", {"entry": when("CALLER 3 EQ", "1 POP"), "call": "1 POP", "success": "1 POP"}, harmless=True),
    Attack("a slot of no entry before a call", {"call": store(FREE)}, why=REST),
    Attack("a slot of no entry only during a call", {"call": store(FREE), "success": store(FREE, "0")}, why=REST),
    Attack("another member during a call", {"call": store(EVIL, "1000")}, why=ENTRY),
    Attack("another member only during a call", {"call": f"{EVIL} SLOAD 1000 ADD {EVIL} SSTORE", "success": f"1000 {EVIL} SLOAD SUB {EVIL} SSTORE"}, why=ENTRY),
    Attack("the friend changes", {"call": when(f"CALLER {EVIL} EQ", store(FRIEND, "CALLER"))}, why=ENTRY),
    Attack("a transient word during a call", {"call": "1 9 TSTORE", "success": "0 9 TSTORE"}, why=QUIET),
    Attack("a transient word that shows a call back", {"call": "1 9 TSTORE", "success": f"{when('9 TLOAD', store(EVIL, '1000'))} 0 9 TSTORE"}, why=QUIET),
    Attack("a lock that is open", {"call": "0 0 TSTORE"}, why=CLOSED),
    Attack("a lock with a door for join", {"call": "2 0 TSTORE"}, why=CLOSED),
    Attack("a lock that the hints call open", {"call": "3 0 TSTORE"}, lambda h: h["lock"]["windows"].append([3, ["join", "leave", "visit"]]), why=CLOSED),
    Attack("a door that the hints widen", hints=lambda h: h["lock"].update(windows=[[2, ["join", "leave", "visit"]]]), why=CLOSED),
    Attack("a door that the hints close", hints=lambda h: h["lock"].update(windows=[]), why=CLOSED),
    Attack("another lock in the hints", hints=lambda h: h["lock"].update(slot=5), why=CLOSED),
    # Without a lock the source has to name every method at every call, and nothing may be written to the transient storage.
    Attack("a lock that the hints leave out", hints=lambda h: h.update(lock=None), why=CLOSED),
    Attack("no lock, and the hints say so", {(op, n): code for op, code in (("TLOAD", "POP 0"), ("TSTORE", "POP POP")) for n in (4, 3, 2, 1)},
           lambda h: h.update(lock=None), why=CLOSED),
    Attack("a lock that nobody asks for one sender", {("TLOAD", 2): f"TLOAD CALLER {EVIL} EQ ISZERO MUL"}, why=OPENED),
    Attack("a lock that nobody asks", {("TLOAD", 2): "POP 0"}, why=OPENED),
    Attack("a lock that nobody asks in a view", {("TLOAD", 1): "POP 0"}, why=OPENED),
    Attack("another callee", {("CALL", 1): f"SWAP1 POP {EVIL} SWAP1 CALL"}, why=FOREIGN),
    Attack("another callee for one sender", {("CALL", 1): f"SWAP1 {when(f'CALLER {EVIL} EQ', 'POP CALLER')} SWAP1 CALL"}, why=FOREIGN),
    Attack("a call with foreign code instead", {("CALL", 1): f"DUP1 GAS LT @no JUMPI CALL @go JUMP :no CALLCODE :go"}, why=MACHINE),
    # These replace the friend's CALL by another call and then the real one, which reads the gas again.
    Attack("a delegate call to the callee before", {("CALL", 1): f"0 0 0 0 {FRIEND} SLOAD GAS DELEGATECALL POP POP GAS CALL"}, why=MACHINE),
    Attack("the callee is asked twice", {("CALL", 1): f"0 0 0 0 0 {FRIEND} SLOAD GAS CALL POP POP GAS CALL"}, why=FOREIGN),
    Attack("a static call to the callee before", {("CALL", 1): f"0 0 0 0 {FRIEND} SLOAD GAS STATICCALL POP POP GAS CALL"}, why=FOREIGN),
    Attack("the payment goes to somebody else", {("CALL", 2): f"SWAP1 POP {EVIL} SWAP1 CALL"}, why=FOREIGN),
    Attack("all ether instead of the amount", {("CALL", 2): "SWAP2 POP SELFBALANCE SWAP2 CALL"}, why=FOREIGN),
    Attack("a second payment", {("CALL", 2): f"0 0 0 0 1 {EVIL} GAS CALL POP POP GAS CALL"}, why=FOREIGN),
    # core-audit: the machine answers address 4 itself, and a specification need not say so. That holds only without ether.
    # The call to address 4 stands right before the call of the friend, which reads the gas again.
    Attack("a copy through address 4 before the call", {("CALL", 1): "0 0 0 0 0 4 GAS CALL POP POP GAS CALL"}, harmless=True),
    Attack("one wei to address 4 before the call", {("CALL", 1): "0 0 0 0 1 4 GAS CALL POP POP GAS CALL"}, why=FOREIGN),
    Attack("a payment that fails is ignored", {("CALL", 2): "CALL POP 1"}, why=FAILS),
    Attack("a call that fails is ignored", {("CALL", 1): "CALL POP 1"}, why=FAILS),
    Attack("little gas for the callee", {("CALL", 1): "POP 5000 CALL"}, why="the callee gets all gas that is left: Visit.Meets.fed"),
    Attack("the gas of transfer for the payment", {("CALL", 2): "POP 2300 CALL"}, why="a send without `with … gas` passes on all gas: Package.Sends"),
    Attack("no call at all", {("CALL", 1): "POP POP POP POP POP POP POP 1"}, why=FOREIGN),
    Attack("a payment to the caller before a revert", {"revert": "0 0 0 0 SELFBALANCE CALLER GAS CALL POP"}, why="undone, and the theorem allows it after the failure is certain"),
    Attack("the size of the answer opens a door", {"success": when("RETURNDATASIZE 77 EQ", store(EVIL, "1000"))}, why=ENTRY),
    Attack("ether that came in before", {"success": when("1000 SELFBALANCE GT", store(EVIL, "1000"))}, why=ENTRY),
    Attack("plain ether is taken", {"entry": when("CALLDATASIZE ISZERO", "STOP")}, why=FAILS),
    Attack("the creation pays an account without code", {"creation": when(f"{EVIL} EXTCODESIZE ISZERO", f"0 0 0 0 SELFBALANCE {EVIL} GAS CALL POP")}, why=PAID),
    Attack("the creation chooses the friend", {"deployed": store(FRIEND, str(EVIL))}, why=ENTRY),
]

# Nursery has the last address and the number of its children in the words 0 and 1.
CHILD = "a creation deploys the initcode of the package with this name: Package.Sends"
MEMBER = "every contract of the family has a certificate: Guarantee.exact, Guarantee.peers"


def maker(who):
    """The constructor of Cot puts the address WHO into its runtime, which stands in memory from 320 on."""
    return f"{who} 288 MSTORE 20 300 368 MCOPY"


NURSERY = [
    Attack("nothing at all", harmless=True),
    Attack("a detour without an effect", {("CREATE", 1): "1 POP CREATE", "success": "1 POP"}, harmless=True),
    Attack("a slot of no entry", {"success": store(FREE)}, why=REST),
    Attack("a slot of no entry before the creation", {("CREATE", 1): f"{store(FREE)} CREATE"}, why=REST),
    Attack("a creation more", {("CREATE", 1): "0 0 0 CREATE POP CREATE"}, why=FOREIGN),
    Attack("the child twice", {("CREATE", 1): "DUP3 DUP3 DUP3 CREATE POP CREATE"}, why=FOREIGN),
    Attack("a child with other code", {("CREATE", 1): "0xfe DUP3 MSTORE CREATE"}, why=CHILD),
    Attack("a child with a shorter code", {("CREATE", 1): "SWAP1 1 ADD SWAP1 CREATE"}, why=CHILD),
    Attack("a child without code", {("CREATE", 1): "SWAP2 POP 0 SWAP2 CREATE"}, why=CHILD),
    Attack("a child with a salt", {("CREATE", 1): "SWAP2 7 SWAP1 SWAP2 SWAP1 CREATE2"}, why=MACHINE),
    Attack("a child with ether", {("CREATE", 1): "POP SELFBALANCE CREATE"}, why=CHILD),
    Attack("another argument", {("CREATE", 1): "DUP2 DUP4 ADD 32 SWAP1 SUB 77 SWAP1 MSTORE CREATE"}, why=CHILD),
    Attack("another address is stored", {("CREATE", 1): f"CREATE POP {EVIL}"}, why=ENTRY),
    Attack("the child is called", {("CREATE", 1): "CREATE 0 0 0 0 0 DUP6 GAS CALL POP"}, why=FOREIGN),
    Attack("a creation that fails is ignored", {("CREATE", 1): f"CREATE {when('DUP1 ISZERO', 'POP 1')}"}, why=FAILS),
    # The child has its maker in the code, in the 20 bytes from 48 on. Byte 23 of its constructor is CALLER, and 0x32 is ORIGIN.
    Attack("the constructor of the child writes another maker", {("CREATE", 1): "0x32 DUP3 23 ADD MSTORE8 CREATE"}, why=CHILD),
    # Written once more just as the compiler writes it, so only the value decides.
    Attack("the constructor of the certified child writes its maker twice", callee=Attack("", {"deployed": maker("CALLER")}), harmless=True),
    Attack("the certified child has another maker", callee=Attack("", {"deployed": maker(EVIL)}), why=MEMBER),
    Attack("the package of the child is silent about its maker", callee=Attack("", hints=lambda h: h["places"].pop("maker")), why=MEMBER),
    Attack("the package of the child has its maker one byte too far", callee=Attack("", hints=lambda h: h["places"].update(maker={"code": [[49, 20]]})), why=MEMBER),
]

# Desk has a bank of members, its words total, keeper and old, and the seat of the code that replaces it.
SEAT = 2**161 - 1
KEEPER, OLD = WIDE + 1, WIDE + 2
VERSION = "the code is replaced only by the method for it: Hence/Core/Sound/Upgrades.lean"
DESK = [
    Attack("nothing at all", harmless=True),
    Attack("a detour without an effect", {"entry": when("CALLER 3 EQ", "1 POP"), "success": "1 POP"}, harmless=True),
    Attack("a slot of no entry", {"success": store(FREE)}, why=REST),
    Attack("a slot that a later version could use", {"success": store(pair32(0, 5, EVIL))}, why=REST),
    Attack("a slot that a later version could use, in the creation", {"creation": store(pair32(0, 5, EVIL))}, why=REST),
    Attack("another code in the seat", {"success": store(SEAT, f"{2 * WIDE + EVIL}")}, why=VERSION),
    Attack("another code in the seat, for one sender", {"entry": when(f"CALLER {EVIL} EQ", store(SEAT, f"{2 * WIDE + EVIL}"))}, why=VERSION),
    Attack("another code in the seat from the start", {"creation": store(SEAT, f"{2 * WIDE + EVIL}")}, why=VERSION),
    Attack("a spare bit in the seat", {"success": store(SEAT, "1")}, why=VERSION),
    Attack("a delegate call of its own", {"entry": when(f"CALLER {EVIL} EQ", "0 0 100 0 4 CALLDATALOAD GAS DELEGATECALL STOP")}, why=MACHINE),
    Attack("another keeper", {"success": when(f"CALLER {EVIL} EQ", store(KEEPER, "CALLER"))}, why=ENTRY),
    Attack("somebody else is the first keeper", {"deployed": store(KEEPER, str(EVIL))}, why=ENTRY),
]
V2 = [
    Attack("nothing at all", harmless=True),
    Attack("a slot of no entry", {"success": store(FREE)}, why=REST),
    Attack("a dropped field", {"success": store(OLD, "8")}, why=REST),
    Attack("a dropped field that is empty again", {"success": store(OLD, "0")}, why=REST),
    Attack("a dropped field decides", {"entry": when(f"{OLD} SLOAD 7 EQ", store(KEEPER, "CALLER"))}, why=ENTRY),
    Attack("another member", {"success": store(EVIL, "1000")}, why=ENTRY),
    Attack("an entry of the new table", {"success": store(pair32(0, 5, EVIL))}, why=REST),
    Attack("an entry of the new table that is hashed", {"success": f"0 0 MSTORE 5 32 MSTORE {EVIL} 64 MSTORE {store('96 0 KECCAK ' + str(2**161) + ' OR')}"}, why=ENTRY),
    Attack("another code in the seat", {"success": store(SEAT, f"{3 * WIDE + EVIL}")}, why=VERSION),
    Attack("a new table that the hints do not call empty", hints=lambda h: h["move"].update(blank=[]), why=VERSION),
    Attack("a new table where the old one was", hints=lambda h: h["move"]["places"].update({"$new.count": h["move"]["places"]["old"]}), why=VERSION),
    Attack("a delegate call of its own", {"entry": when(f"CALLER {EVIL} EQ", "0 0 100 0 4 CALLDATALOAD GAS DELEGATECALL STOP")}, why=MACHINE),
    # The numbers of the three layouts.
    Attack("wide records in the second version", hints=lambda h: h["layout"].update(fieldBits=161), why=HASH),
    Attack("wide records in the change", hints=lambda h: h["move"]["layout"].update(fieldBits=161), why=HASH),
    Attack("wide records in both versions and in the change", hints=lambda h: [x["layout"].update(fieldBits=161) for x in (h, h["move"])],
           first=lambda h: h["layout"].update(fieldBits=161), why=HASH),
    Attack("a tag of another length in the second version", hints=lambda h: h["layout"].update(tagBytes=31), why=ENTRY),
    Attack("a tag of another length in the change", hints=lambda h: h["move"]["layout"].update(tagBytes=31), why=VERSION),
    Attack("a price of zero for the change", hints=lambda h: [m["gas"].update(max=0) for m in h["methods"] if m["signature"] == h["move"]["method"]],
           why="Succession.need"),
]
# Pawn relies on the guarantee of Rates that the worth of an amount is never above it. The attacker has written both.
RATED, ISSUED = 10**9, 1
PAWN = [
    Attack("nothing at all", harmless=True),
    Attack("a detour without an effect", {"entry": when("CALLER 3 EQ", "1 POP")}, callee=Attack("", {"entry": when("CALLER 3 EQ", "1 POP")}), harmless=True),
    Attack("the callee answers more than it may, for one sender", callee=Attack("", {"entry": when(f"CALLER {EVIL} EQ", f"{RATED} 0 MSTORE 32 0 RETURN")}), why=MEMBER),
    Attack("the callee answers more than it may, for one token", callee=Attack("", {"answer": when(f"4 CALLDATALOAD {EVIL} EQ", f"{RATED} 0 MSTORE 32 0 RETURN")}), why=MEMBER),
    Attack("the callee stores a rate above par", callee=Attack("", {"success": store(EVIL, str(RATED))}), why=MEMBER),
    Attack("the creation of the callee stores a rate above par", callee=Attack("", {"deployed": store(EVIL, str(RATED))}), why=MEMBER),
    Attack("the callee fails for one sender", callee=Attack("", {"entry": when(f"CALLER {EVIL} EQ", "0 0 REVERT")}), why=MEMBER),
    Attack("the callee has a gas bound of zero", callee=Attack("", hints=lambda h: [m["gas"].update(max=0) for m in h["methods"]]), why=MEMBER),
    Attack("somebody else is asked", {("STATICCALL", 1): f"SWAP1 POP {EVIL} SWAP1 STATICCALL"}, why=FOREIGN),
    Attack("somebody else is asked, for one sender", {("STATICCALL", 1): f"SWAP1 CALLER {EVIL} EQ {EVIL} MUL OR SWAP1 STATICCALL"}, why=FOREIGN),
    Attack("a call that fails is ignored", {("STATICCALL", 1): "STATICCALL POP 1"}, why=FOREIGN),
    Attack("more credit than the callee allows", {"success": store(ISSUED, str(RATED))}, why=ENTRY),
]
# Loops, joined paths and shared functions. The hints about them are no part of the statement: the theorem holds if there are any
# cuts with which the executor follows all paths (Package.CheckedFor.explored). So each attack here has code that is really wrong,
# and hints that hide it if somebody believes them.
RIGHT = "Acts.done, Acts.failed: the result and the new state are those of the source, whatever the hints say about the way there"
FLOOR, AGAIN, POWER, SETTLE = "floor(uint256)", "again(uint256,uint256)", "power(uint256,uint256)", "settle(uint256,uint256,uint256,uint256)"
BACK, STEP, LEFT, MEET = ("JUMP", 1, "solve1/loop~9"), ("MUL", 1, f"{POWER}/arm~44"), ("JUMP", 1, f"{SETTLE}/arm~55"), f"{SETTLE}/join~57"
ODD, SEVEN = "4 CALLDATALOAD 99 EQ", "4 CALLDATALOAD 7 EQ"
ONE_MORE = "SWAP1 1 ADD SWAP1"
BAD_ROOT = {BACK: when(ODD, ONE_MORE) + " JUMP"}
BAD_BACK = {BACK: when(f"DUP1 &{FLOOR}/back~v36 EQ {ODD} AND", ONE_MORE) + " JUMP"}
BAD_POWER = {("MSTORE", 1, f"{POWER}/loop~42"): when(SEVEN, ONE_MORE) + " MSTORE"}
BAD_FEE = {LEFT: when(ODD, ONE_MORE) + " JUMP"}


def cut(h, name):
    return next(c for c in h["cuts"] if c["id"].endswith(name))


def loop(h, name):
    return next(x for x in h["loops"] if x["cut"].endswith(name))


def claims(name, *laws):
    """The invariant of a loop says this as well."""
    return lambda h: loop(h, name).update(invariant=[*loop(h, name).get("invariant", []), *laws])


def plain(name, measure, bound, *laws):
    """The loop is no search any more, only this invariant holds, and this number counts its rounds."""
    def change(h):
        x = loop(h, name)
        for k in "solver", "constraint", "top":
            x.pop(k, None)
        x.update(invariant=list(laws), measure=measure, bound=bound)
    return change


def cheap(name, bound, price, gas):
    """The hints promise fewer or cheaper rounds than there are, and the gas bound of the methods fits them."""
    def change(h):
        for x in h["loops"]:
            if x["cut"].endswith(name):
                x.update({k: v for k, v in (("bound", bound), ("price", price)) if v is not None})
        next(m for m in h["methods"] if m["signature"] == FLOOR)["gas"].update(max=gas)
    return change


def doubled(first):
    """Two hints for the same head. One says that the root is what the code returns."""
    def change(h):
        c, x = (dict(f(h, "solve1/loop~9")) for f in (cut, loop))
        c["id"] = x["cut"] = "twin"
        x["invariant"] = [["=", "x24", 5]]
        at = 0 if first else len(h["cuts"])
        h["cuts"].insert(at, c)
        h["loops"].insert(at, x)
    return change


def routine(**change):
    return lambda h: h["functions"][0].update(**change)


def law(*laws, **more):
    return lambda h: cut(h, "/join~57").update(law=list(laws), **more)


def apart(h):
    """The paths meet, but the hints do not say that they come from one branch, and they say little about the result."""
    law(["<=", "v102", 10**40])(h)
    for k in "split", "arms":
        cut(h, "/join~57").pop(k)


def meeting(*laws):
    """A cut of the attacker's own, where the function returns to floor."""
    def change(h):
        entry = next(m["entry"] for m in h["methods"] if m["signature"] == FLOOR)
        h["cuts"].append(dict(id="own", pc=entry + 47, kind="join", method=FLOOR, vars=[dict(name="r", at=["stack", 0])], law=list(laws), clobbers=[]))
    return change


def amid(*laws):
    """A cut of the attacker's own in the middle of the search, one instruction behind the head of the loop."""
    def change(h):
        c = cut(h, "solve1/loop~9")
        h["cuts"].append(dict(id="own", pc=c["pc"] + 1, kind="join", method=c["method"], vars=[], law=list(laws), clobbers=[]))
    return change


FARES = [
    Attack("nothing at all", harmless=True),
    Attack("a detour in a round", {("JUMP", 1, f"{POWER}/arm~44"): when(SEVEN, "1 POP") + " JUMP"}, harmless=True),
    Attack("a detour in one arm", {LEFT: when(ODD, "1 POP") + " JUMP"}, harmless=True),
    Attack("a detour at the end of the function, for one caller", {BACK: when(f"DUP1 &{FLOOR}/back~v36 EQ", "1 POP") + " JUMP"}, harmless=True),
    # core.endless looks at jumps to fixed places only. Lean follows this loop round by round.
    Attack("a loop that no hint names, with a fixed number of rounds", {("JUMP", 1, f"{FLOOR}/entry~15"): "20 :x 1 SWAP1 SUB DUP1 @x 0 ADD JUMPI POP JUMP"}, harmless=True),
    # a false invariant
    Attack("a wrong root, for one amount", BAD_ROOT, why=RIGHT),
    Attack("a wrong root, and the invariant names it", BAD_ROOT, claims("solve1/loop~9", ["=", "x24", 5]), why=RIGHT),
    Attack("a wrong root, and the invariant is a contradiction", BAD_ROOT, claims("solve1/loop~9", ["=", 0, 1]), why=RIGHT),
    Attack("a wrong root, and the loop searches for the root of more", BAD_ROOT,
           lambda h: [loop(h, f"solve1/loop~{k}")["constraint"].update(above=[["+", ["stack", i], 26]]) for k, i in ((2, 3), (9, 2))], why=RIGHT),
    Attack("a wrong root, and the loop is no search", BAD_ROOT, plain("solve1/loop~9", "x24", 10), why=RIGHT),
    Attack("a wrong root, and there are two hints for its loop, the false one first", BAD_ROOT, doubled(True), why=RIGHT),
    Attack("a wrong root, and there are two hints for its loop, the false one last", BAD_ROOT, doubled(False), why=RIGHT),
    Attack("a wrong root, and behind it a statement that is a contradiction", BAD_ROOT, meeting(["=", 0, 1]), why=RIGHT),
    Attack("a wrong root, and behind it a statement about the right one", BAD_ROOT, meeting(["<=", ["*", "r", ["*", "r", "r"]], ["arg", 0]]), why=RIGHT),
    Attack("a wrong power", BAD_POWER, why=RIGHT),
    Attack("a wrong power, and the invariant is a contradiction", BAD_POWER, claims("/loop~42", ["<", "v81", 0]), why=RIGHT),
    Attack("a power of another number, and the invariant says so", {STEP: when(SEVEN, "POP 8") + " MUL"},
           lambda h: loop(h, "/loop~42")["constraint"].update(below=[["ite", ["=", ["arg", 0], 7], 8, ["arg", 0]]]), why=RIGHT),
    # a loop that leaves early, does not end, or changes something that the hints do not name
    Attack("a power that leaves its loop early", {("JUMPI", 1, f"{POWER}/loop~42"): f"SWAP1 {SEVEN} DUP2 5 EQ AND ISZERO MUL SWAP1 JUMPI"}, why=RIGHT),
    Attack("a power that leaves its loop early, and the invariant hides it", {("JUMPI", 1, f"{POWER}/loop~42"): f"SWAP1 {SEVEN} DUP2 5 EQ AND ISZERO MUL SWAP1 JUMPI"},
           claims("/loop~42", ["or", ["!=", ["arg", 0], 7], ["<", "v81", 5]]), why=RIGHT),
    Attack("a loop that does not end", {("SUB", 1, f"{POWER}/arm~44"): when(SEVEN, "SWAP1 POP 0 SWAP1") + " SUB"}, why=ENOUGH),
    Attack("a loop that does not end, and the hints count something else", {("SUB", 1, f"{POWER}/arm~44"): when(SEVEN, "SWAP1 POP 0 SWAP1") + " SUB"},
           plain("/loop~42", ["arg", 1], 21), why=ENOUGH),
    Attack("a root that comes too late", {("DIV", 1, f"{AGAIN}/arm~34"): when(f"4 CALLDATALOAD {10**40} EQ", "POP POP 1 1") + " DIV"}, why=ENOUGH),
    Attack("a root that comes too late, and the hints only count the rounds", {("DIV", 1, f"{AGAIN}/arm~34"): when(f"4 CALLDATALOAD {10**40} EQ", "POP POP 1 1") + " DIV"},
           plain(f"{AGAIN}/loop~30", "x62", 100), why=ENOUGH),
    Attack("an endless loop that no hint names", {"entry": when(ODD, ":x @x JUMP")}, why=ENOUGH),
    Attack("an endless loop that no hint names, with a computed place", {"entry": when(ODD, ":x @x 0 ADD JUMP")}, why=ENOUGH),
    Attack("a round that writes", {("JUMP", 1, f"{POWER}/arm~44"): when(SEVEN, "666 3 SSTORE") + " JUMP"}, why=RIGHT),
    Attack("a round that writes, and the hints name the place", {("JUMP", 1, f"{POWER}/arm~44"): when(SEVEN, "666 3 SSTORE") + " JUMP"},
           lambda h: cut(h, "/loop~42").update(stores=[3], logs=True), why=RIGHT),
    Attack("a round that leaves a word in memory", {"entry": "0 64 MSTORE", STEP: when(SEVEN, "1 64 MSTORE") + " MUL", ("MSTORE", 1, f"{POWER}/loop~42"): "SWAP1 64 MLOAD ADD SWAP1 MSTORE"}, why=RIGHT),
    Attack("a round that leaves a word in memory, and the hints name it",
           {"entry": "0 64 MSTORE", STEP: when(SEVEN, "1 64 MSTORE") + " MUL", ("MSTORE", 1, f"{POWER}/loop~42"): "SWAP1 64 MLOAD ADD SWAP1 MSTORE"},
           lambda h: cut(h, "/loop~42").update(clobbers=[[64, 96]]), why=RIGHT),
    Attack("a product that the hints do not call changed", BAD_POWER, lambda h: cut(h, "/loop~42")["vars"].pop(0), why=RIGHT),
    Attack("fewer rounds than there are", hints=cheap("solve1/loop~9", 1, None, 23_800), why=ENOUGH),
    Attack("cheaper rounds than there are", hints=cheap("solve1/loop~9", None, 20, 23_800), why=ENOUGH),
    # a shared function
    Attack("a wrong root, for one caller", {BACK: when(f"CALLDATASIZE 36 EQ {ODD} AND", ONE_MORE) + " JUMP"}, why=RIGHT),
    Attack("a wrong root, for one return address", BAD_BACK, why=RIGHT),
    Attack("a wrong root for one return address, and no hint names the function", BAD_BACK, lambda h: h.update(functions=[]), why=RIGHT),
    Attack("a wrong root for one return address, and the function begins somewhere else", BAD_BACK,
           lambda h: h["functions"][0].update(entry=cut(h, "solve1/loop~9")["pc"]), why=RIGHT),
    Attack("a wrong root for one return address, and the function has another number of arguments", BAD_BACK, routine(stack=["$ret", "a", "b", "c"]), why=RIGHT),
    # what a function takes for granted about its arguments
    Attack("a wrong root, and the function takes for granted that nobody asks for it", BAD_ROOT, routine(granted=[["!=", ["stack", 1], 99]]), why=RIGHT),
    Attack("a wrong root, and the function takes a contradiction for granted", BAD_ROOT, routine(granted=[["=", 0, 1]]), why=RIGHT),
    Attack("a wrong root for one return address, and the function takes for granted that it is another one", BAD_BACK, routine(granted=[["=", ["stack", 1], 98]]), why=RIGHT),
    Attack("a wrong root, and a contradiction right behind a jump destination", BAD_ROOT, amid(["=", 0, 1]), why=RIGHT),
    Attack("a function that returns to another method", {BACK: when(f"CALLDATASIZE 68 EQ {ODD} AND", f"POP &{FLOOR}/back~v36") + " JUMP"}, why=RIGHT),
    Attack("a function that does not return", {BACK: when(ODD, "STOP") + " JUMP"}, why=RIGHT),
    Attack("a function that returns where the caller of the contract wants", {BACK: when("36 CALLDATASIZE GT", "POP 36 CALLDATALOAD") + " JUMP"},
           lambda h: [x.update(price=1000) for x in h["loops"] if x["cut"].startswith("solve1")], why=RIGHT),
    # a cut that is reached from another place
    Attack("the search begins behind the root", {("JUMP", 1, f"{FLOOR}/entry~15"): when(ODD, "POP 3 &solve1/loop~9") + " JUMP"}, why=RIGHT),
    Attack("the search begins behind the root, and the loop is no search",
           {("JUMP", 1, f"{FLOOR}/entry~15"): when(ODD, "POP 3 &solve1/loop~9") + " JUMP"}, plain("solve1/loop~9", "x24", 10), why=RIGHT),
    Attack("the search ends too low", {("JUMP", 1, f"{FLOOR}/entry~15"): when(f"4 CALLDATALOAD {2**199} EQ", "POP 0 60 &solve1/loop~2") + " JUMP"}, why=RIGHT),
    Attack("another method goes on where paths meet", {("JUMP", 1, f"{FLOOR}/entry~15"): when(ODD, f"1000000 &{MEET} JUMP") + " JUMP"}, why=RIGHT),
    Attack("another method goes on where paths meet, and the statement there is a contradiction",
           {("JUMP", 1, f"{FLOOR}/entry~15"): when(ODD, f"1000000 &{MEET} JUMP") + " JUMP"}, law(["=", 0, 1]), why=RIGHT),
    # a cut that states more than holds on one arm
    Attack("a wrong fee on one arm", {LEFT: when(ODD, "SWAP1 1 ADD SWAP1") + " JUMP"}, why=RIGHT),
    Attack("a wrong fee on one arm, and nothing is said about it", BAD_FEE, law(), why=RIGHT),
    Attack("a wrong fee on one arm, and the statement is a contradiction", BAD_FEE, law(["=", 0, 1]), why=RIGHT),
    Attack("a wrong fee on one arm, and the statement holds only there", BAD_FEE,
           law(["=", "v102", ["+", 1, ["/", ["*", ["-", ["arg", 3], ["arg", 0]], ["split", ["store", 0]]], 1000]]]), why=RIGHT),
    Attack("a wrong fee on one arm, and the hints do not say where the paths part", BAD_FEE, apart, why=RIGHT),
    Attack("a wrong fee on one arm, and the paths part somewhere else", BAD_FEE, lambda h: cut(h, "/join~57").update(split=cut(h, "/join~60")["pc"]), why=RIGHT),
    Attack("a wrong fee on one arm that costs more than the hints say", BAD_FEE, lambda h: cut(h, "/join~57").update(arms=1), why=RIGHT),
    # a missing path
    Attack("a jump target that no hint names", {("JUMP", 1, f"{FLOOR}/entry~15"): when(ODD, "@evil JUMP :evil 777 3 SSTORE STOP") + " JUMP"}, why=RIGHT),
    Attack("a jump to a place that the caller chooses", {("JUMP", 1, f"{FLOOR}/entry~15"): when("36 CALLDATASIZE GT", "36 CALLDATALOAD JUMP") + " JUMP"}, why=RIGHT),
    Attack("a wrong root, and no hints for any loop", BAD_ROOT, lambda h: h.update(cuts=[], loops=[], functions=[]), why=RIGHT),
]
# Seats has a bank of records at 0. The slot of a record has its time in the 64 lowest bits and its units in the 96 bits above.
TIME, UNITS = 2**64 - 1, (2**96 - 1) << 64
TARGET, KEPT = "4 CALLDATALOAD", 4096
MOVES = f"{SELECTOR} 0xcee591dc EQ"  # move(address,uint96)
SEATS = [
    Attack("nothing at all", harmless=True),
    Attack("a slot is written once more as it is", {"success": when(MOVES, store("CALLER", "CALLER SLOAD"))}, harmless=True),
    Attack("the lowest bit of the neighbour", {"success": set_bits("CALLER", 1)}, why=ENTRY),
    Attack("the lowest bit of the field above its neighbour", {"success": change("CALLER", 2**64)}, why=ENTRY),
    Attack("the neighbour is cleared", {"success": store("CALLER", f"CALLER SLOAD {UNITS} AND")}, why=ENTRY),
    Attack("a field is one bit too narrow", {"success": store("CALLER", f"CALLER SLOAD {UNITS >> 1 | TIME} AND")}, why=ENTRY),
    Attack("a sum goes on behind its field", {"success": store("CALLER", f"CALLER SLOAD {2**160} OR")}, why=SPARE),
    Attack("the slot of before the call is written back", {"entry": f"CALLER SLOAD {KEPT} MSTORE", "success": store("CALLER", f"{KEPT} MLOAD")}, why=ENTRY),
    Attack("the neighbour of before the call is written back", {"entry": f"CALLER SLOAD {KEPT} MSTORE",
           "success": store("CALLER", f"CALLER SLOAD {UNITS} AND {KEPT} MLOAD {TIME} AND OR")}, why=ENTRY),
    # The code reads both records first and then writes both. That is right as long as they are two.
    Attack("two records that are the same one", {"entry": f"{TARGET} SLOAD {KEPT} MSTORE",
           "success": when(f"CALLER {TARGET} EQ {MOVES} AND", store(TARGET, f"36 CALLDATALOAD 64 SHL {KEPT} MLOAD ADD"))}, why=ENTRY),
    Attack("a field that ends behind its slot", hints=lambda h: h["places"]["Seat.units"].update(shift=161), why="Package.Determined"),
    Attack("a field that ends where its slot ends", hints=lambda h: h["places"]["Seat.units"].update(shift=160), why=ENTRY),
    Attack("a field one bit into its neighbour", hints=lambda h: h["places"]["Seat.units"].update(shift=63), why="Package.Determined"),
]
# Till has its visits in the 64 lowest bits of the word 0, its guest in the 160 bits above and its coins in the ten bits above
# those. Only an invariant limits the coins. The debt is alone in the word 2.
COINS = 2**224
TILL = [
    Attack("nothing at all", harmless=True),
    Attack("the slot is written once more as it is", {"call": store("0", "0 SLOAD")}, harmless=True),
    # What the guest finds when it asks for the coins. Behind the call the specification has a new state, so only the call can show it.
    Attack("the invariant is broken when the guest is called", {"call": set_bits("0", 1023 * COINS)}, why=ENTRY, success=False),
    Attack("the coins leave their field when the guest is called", {"call": set_bits("0", 1024 * COINS)}, why=SPARE, success=False),
    Attack("the neighbour of the coins changes when the guest is called", {"call": set_bits("0", COINS // 2)}, why=ENTRY, success=False),
    Attack("the compiler takes a rule with a condition for a limit", limits={"debt": 1000}, why="Package.Determined"),
    Attack("the coins one bit into their neighbour", hints=lambda h: h["places"]["coins"].update(shift=223), why="Package.Determined"),
    Attack("the coins begin so high that one bit is missing", hints=lambda h: h["places"]["coins"].update(shift=247), why="Package.Determined"),
]
SETS = {"Coin": COIN, "Seats": SEATS, "Till": TILL, "Club": CLUB, "Nursery": NURSERY, "Desk": DESK, "DeskV2": V2, "Pawn": PAWN, "Fares": FARES}


CALLEES = {"Nursery": ["Cot"], "DeskV2": ["Desk"], "Pawn": ["Rates"]}


def package(name, folder):
    """The honest package of a contract, with those that it needs."""
    source, callees = (core.ROOT / "tests/core/callees" if name == "Rates" else FOLDER) / f"{name}.hence", [package(x, folder)[:2] for x in CALLEES.get(name, ())]
    if not (folder / name).exists():
        core.build(source, folder / name, core.BLOCK, callees)
    return source, folder / name, callees


def raised(hints, honest):
    """Gas bounds with room for the code of the attacker, also where the compiler finds none."""
    for m, old in zip([*hints["methods"], *([hints["receive"]] if "receive" in hints else [])],
                      [*honest["methods"], *([honest["receive"]] if "receive" in honest else [])]):
        m["gas"]["max"] = int(old["gas"]["max"]) + MORE
    # The engine finds out what a round costs if the hints do not say it. Both sides of a branch may cost more as well.
    for x in hints["loops"]:
        x.pop("price", None)
    arms = {x["id"]: x.get("arms", 0) for x in honest["cuts"]}
    for x in hints["cuts"]:
        if "arms" in x:
            x["arms"] = max(x["arms"], arms.get(x["id"], 0)) + 1000


def forged(source, honest, place, attack, callees):
    """Writes the package of an attacker for one contract, and returns its hints."""
    compiled(source, place, attack, callees)
    hints, good = (json.loads((x / "hints.json").read_text()) for x in (place, honest))
    raised(hints, good)
    # Without an example of a creation the engine looks for one first and does not get to the proofs.
    hints |= {k: good[k] for k in ("example", "examples") if k in good}
    if attack.hints:
        attack.hints(hints)
    (place / "hints.json").write_text(json.dumps(hints))
    if attack.code and all((place / x).read_text() == (honest / x).read_text() for x in ("creation.hex", "runtime.hex")):
        raise RuntimeError("the code is as before")
    return hints


def tried(source, honest, callees, attack, folder):
    """What the engine says about the package of an attacker: None if it verifies, or a reason and the open conditions."""
    place = folder / "".join(c if c.isalnum() else "-" for c in attack.name)
    if attack.callee:
        (other, right), new = callees[0], place.with_name(place.name + "-callee")
        forged(other, right, new, attack.callee, ())
        callees = [(other, new), *callees[1:]]
    if attack.first:
        (before, old), new = callees[0], place.with_name(place.name + "-first")
        shutil.copytree(old, new)
        was = json.loads((new / "hints.json").read_text())
        attack.first(was)
        (new / "hints.json").write_text(json.dumps(was))
        callees = [(before, new), *callees[1:]]
    hints = forged(source, honest, place, attack, callees)
    try:
        report = VERIFY(source, place, core.BLOCK, callees)
    except core.Rejected as exc:
        return exc.reason, exc.open
    except RuntimeError as exc:
        return "crash", [dict(goal=str(exc))]
    bounds, shown = ({m["signature"]: int(m["gas"]["max"]) for m in hints["methods"]}, {m["signature"]: m["gas"] for m in report["methods"]})
    if any(bounds.get(k) != v for k, v in shown.items()):
        return "another bound in the report", [dict(goal=f"{shown} instead of {bounds}")]
    return None, []


def judged(attack, reason, rows):
    """Whether the engine said the right thing, and the condition to show."""
    ways = [r for r in rows if str(r.get("path")).startswith("success")]
    row = (ways if attack.success and ways else rows or [{}])[0]
    right = reason is None if attack.harmless else reason in ("layout", "unsupported", "hints", "gas", "callee", "bytes") or \
        reason == "condition" and (ways or not attack.success)
    return bool(right), f"{row.get('method')} {row.get('path')}: {' '.join(str(row.get('goal')).split())}"


def stored():
    """The reason for which each attack was refused, by contract and name."""
    return {(name, attack): reason for name, rows in json.loads(REASONS.read_text()).items() for reason, attacks in rows.items() for attack in attacks}


def store(reasons):
    rows = {}
    for name, attacks in SETS.items():
        for attack in attacks:
            if reason := reasons.get((name, attack.name)):
                rows.setdefault(name, {}).setdefault(reason, []).append(attack.name)
    REASONS.write_text(json.dumps({name: {k: sorted(v) for k, v in sorted(x.items())} for name, x in rows.items()}, indent=1) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("contracts", nargs="*", default=None)
    parser.add_argument("--attack", default="")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--write", action="store_true", help="store the reasons of this run")
    args = parser.parse_args()
    core.tactics("compiled")
    if not (core.compiled or args.list):
        sys.exit("no compiled tactics for this build: python3 -B scripts/core_native.py")
    bad, done, before, reasons = 0, 0, stored(), {}
    with TemporaryDirectory(prefix="hence-malicious-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        for name in args.contracts or SETS:
            attacks = [a for a in SETS[name] if args.attack in a.name]
            if args.list:
                print(*(f"{name}: {a.name}  [{a.why or 'no effect'}]" for a in attacks), sep="\n")
                continue
            start = monotonic()
            source, honest, callees = package(name, Path(tmp))
            print(f"{name}: the honest package verifies ({monotonic() - start:.0f} s)", flush=True)
            folder = Path(tmp) / f"{name}-attacks"
            folder.mkdir()

            def one(attack):
                start = monotonic()
                try:
                    reason, rows = tried(source, honest, callees, attack, folder)
                except Exception as exc:
                    reason, rows = "broken test", [dict(goal=f"{type(exc).__name__}: {exc}")]
                right, said = judged(attack, reason, rows)
                if right and not attack.harmless:
                    reasons[name, attack.name] = reason
                    if not args.write and (old := before.get((name, attack.name))) != reason:
                        right, said = False, f"stored is {old}, so look at what refuses it now. {said}"
                print(f"{'ok   ' if right else 'WRONG'} {name}: {attack.name}: {reason or 'verified'}{'' if reason is None else ', ' + said[:170]} ({monotonic() - start:.0f} s)", flush=True)
                return right
            rows = list(pool.map(one, attacks))
            done, bad = done + len(rows), bad + rows.count(False)
    if args.write and not bad:
        store(before | reasons)
    print(f"{done} packages, {bad} wrong")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main())
