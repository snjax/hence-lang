"""Storage as Solidity and Vyper lay it out: small contracts written by hand, and the same with a fault.

    python3 -B scripts/test_core_layouts.py [NAME] [--jobs N]

Each contract stands for one rule about slots. It has to verify as it is, and each change of its code or of its hints has to be
refused for the reason that stands beside it. None of this code comes from a compiler, so nothing here depends on a version.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import core
from backend.core.evm import keccak, push
from test_core_malicious import CODES

ERC7201 = 0x183a6125c38840424c4a85fa12bab2ab606c4b6d0e7cc73c0c06ba5300eab500
NAMED = {"erc7201": "example.main"}        # the example of the standard, with the slot above
KNOWN = int.from_bytes(keccak((0xbad).to_bytes(32) + (1).to_bytes(32)))     # where account 0xbad has its entry in a mapping at slot 1
KEY, SLOT = {"map": "key-slot"}, {"map": "slot-key"}
FAR = 2**100
LIST_AT = int.from_bytes(keccak((2).to_bytes(32)))       # where a list at slot 2 keeps its elements


def assembled(text):
    """`:x` is a label, `@x` pushes its place, a number is pushed, the rest are instructions."""
    words, at, pc = text.split(), {}, 0
    for w in words:
        if w[0] == ":":
            at[w[1:]] = pc
        pc += 3 if w[0] == "@" else 1 if w[0] == ":" or w in CODES else len(push(int(w, 0)))
    return b"".join(b"\x5b" if w[0] == ":" else b"\x61" + at[w[1:]].to_bytes(2) if w[0] == "@" else bytes([CODES[w]]) if w in CODES else push(int(w, 0))
                    for w in words)


def method(signature, body):
    """One method, and nothing else is answered. BODY ends with an empty stack or with the sum and its slot on it."""
    words = signature.count(",") + 1 if "()" not in signature else 0
    selector = int.from_bytes(keccak(signature.encode())[:4])
    return (f"CALLVALUE @fail JUMPI {4 + 32 * words} CALLDATASIZE LT @fail JUMPI 0 CALLDATALOAD 224 SHR {selector} EQ @run JUMPI "
            f":fail 0 0 REVERT :run {body} STOP")


def add(slot, n="36 CALLDATALOAD"):
    """Adds N to the word at SLOT, and fails if the sum does not fit."""
    return f"{slot} DUP1 SLOAD {n} ADD DUP1 {n} GT @fail JUMPI SWAP1 SSTORE"


def hashed(first, second):
    return f"{first} 0 MSTORE {second} 32 MSTORE 64 0 KECCAK"


WHO = "4 CALLDATALOAD"
SMALL = f"{WHO} 160 SHR @fail JUMPI"
CREDIT = "credit(address,uint256)"


class Case:
    """A contract, where its tables lie, and what must not pass. A fault is a pair of texts, the second one takes the place of the first in
    the body, or it changes the hints, or it is a list of both."""
    def __init__(self, tables, signature, says, body, entries, places, faults, init="", named=()):
        name, _, types = signature.partition("(")
        inputs = ", ".join(f"{'who' if i == 0 else 'n' if t == 'uint256' else 'to'}: {t}" for i, t in enumerate(types[:-1].split(",")))
        said = says if says.startswith("external") else f"external {name}({inputs}) {{\n    {says}\n  }}"
        self.source = f"contract Store {{\n  {tables}\n\n  constructor() payable {{}}\n\n  {said}\n}}\n"
        self.signature, self.body, self.entries, self.places, self.faults, self.init = signature, body, entries, places, faults, init
        self.named = list(named)


def path(root, *steps, fields=1):
    return {"root": root, "steps": list(steps), "fields": fields}


def place(entry, field=0, shift=0):
    return {"entry": entry, "field": field, "shift": shift}


def moved(name, **change):
    return lambda h: h["places"][name].update(change)


def naming(*inputs):
    """The named inputs of the layout: their keccak stands in the code as a constant."""
    return lambda h: h["layout"].__setitem__("named", list(inputs))


def entries(*new, **places):
    def change(h):
        h["layout"]["entries"] = list(new)
        h["places"].update(places)
    return change


PUT = "put(bool,uint256)"       # the language bounds no key of a number yet, so a flag is the index
BIT = f"{WHO} 1 SHR @fail JUMPI"


def PUT_AT(slot):
    return f"36 CALLDATALOAD {slot} SSTORE"


def ROW(size):
    return {"row": 1, "size": size}


UNITS = "relation units(address): uint256\n  state last: address"
CREDITS = "require units(who) + n < 2^256\n    units(who) += n\n    last = who"
LAST = f"{WHO} 0 SSTORE"
ONE = path(1, KEY)

# A string of Solidity that fits its slot: the bytes from the left, twice the length in the lowest byte, which is odd for a long one.
# The argument checked as the language decodes it, its bytes behind the end cleared, and twice its length added.
SAY = ("4 CALLDATALOAD DUP1 64 SHR @fail JUMPI DUP1 4 ADD CALLDATALOAD DUP1 31 LT @fail JUMPI "
       "DUP2 DUP2 ADD 36 ADD CALLDATASIZE LT @fail JUMPI SWAP1 36 ADD CALLDATALOAD 0 NOT DUP3 3 SHL SHR NOT AND "
       "SWAP1 1 SHL ADD 0 SSTORE")
# A string of up to 64 bytes written as Solidity keeps it. A long one: twice its length plus one in the slot, its words behind the
# hash of the slot, the bytes behind its end cleared. A short one: in the slot, and both words behind the hash cleared.
WRITE = ("4 CALLDATALOAD DUP1 64 SHR @fail JUMPI DUP1 4 ADD CALLDATALOAD DUP1 64 LT @fail JUMPI "
         "DUP2 DUP2 ADD 36 ADD CALLDATASIZE LT @fail JUMPI DUP1 32 GT @short JUMPI "
         "DUP1 1 SHL 1 ADD 0 SSTORE 0 0 MSTORE 32 0 KECCAK DUP3 36 ADD CALLDATALOAD DUP2 SSTORE 1 ADD "
         "SWAP2 68 ADD CALLDATALOAD 0 NOT 32 DUP4 SUB 3 SHL SHR NOT AND SWAP1 POP SWAP1 SSTORE STOP "
         ":short SWAP1 36 ADD CALLDATALOAD 0 NOT DUP3 3 SHL SHR NOT AND SWAP1 1 SHL ADD 0 SSTORE "
         "0 0 MSTORE 32 0 KECCAK 0 DUP2 SSTORE 0 SWAP1 1 ADD SSTORE")
# A string of up to 64 bytes as Vyper keeps it: its length in one slot, its words in the next ones, here with the words behind
# a shorter string cleared. Vyper itself leaves them (0.2 to 0.4), and an element that `pop` removes as well: the statement has
# no form yet for words that the state does not fix, so that code is refused.
VYPER = ("4 CALLDATALOAD DUP1 64 SHR @fail JUMPI DUP1 4 ADD CALLDATALOAD DUP1 64 LT @fail JUMPI "
         "DUP2 DUP2 ADD 36 ADD CALLDATASIZE LT @fail JUMPI DUP1 0 SSTORE "
         "DUP2 36 ADD CALLDATALOAD 0 NOT DUP3 3 SHL SHR NOT AND 1 SSTORE DUP1 33 GT @short JUMPI "
         "SWAP1 68 ADD CALLDATALOAD 0 NOT 32 DUP4 SUB 3 SHL SHR NOT AND 2 SSTORE STOP :short 0 2 SSTORE")
VYPER_PLACES = {"name.length": place(0), "name.0": place(0, 1), "name.1": place(0, 2)}
# A list that grows by one element.
ITEM = "entity Item(i: uint256) { value: uint256 }\n  invariant each r: Item, r < length || r.value == 0"
PUSH = "require length + 1 < 2^{0}\n    Item(length).value = who\n    length = length + 1"
PUSHED = "0 SLOAD DUP1 1 ADD DUP1 {0} SHR @fail JUMPI 0 SSTORE 0 0 MSTORE 32 0 KECCAK ADD 4 CALLDATALOAD SWAP1 SSTORE"

# A constructor that clears from a hash to the same hash plus the length in a slot of the new account, as solc 0.8.4 clears
# the words of an old long string that a new contract does not have.
EMPTY = "0 0 KECCAK DUP1 0 SLOAD ADD :loop DUP2 DUP2 GT ISZERO @done JUMPI 0 DUP3 SSTORE SWAP1 1 ADD SWAP1 @loop JUMP :done POP POP"

# Each number of words has its own exit.
TEXT = ("0 SLOAD DUP1 1 AND @fail JUMPI DUP1 255 AND 1 SHR 32 0 MSTORE DUP1 32 MSTORE SWAP1 255 NOT AND 64 MSTORE "
        "@some JUMPI 64 0 RETURN :some 96 0 RETURN")

# A string of up to 64 bytes as Solidity keeps it: a longer one has twice its length plus one in its slot and its words behind
# the hash of the slot. Each number of words has its own exit.
LONG = ("0 SLOAD DUP1 1 AND @long JUMPI DUP1 255 AND 1 SHR 32 0 MSTORE DUP1 32 MSTORE SWAP1 255 NOT AND 64 MSTORE "
        "@some JUMPI 64 0 RETURN :some 96 0 RETURN "
        ":long 1 SHR 32 MSTORE 0 0 MSTORE 32 0 KECCAK DUP1 SLOAD 64 MSTORE 1 ADD SLOAD 96 MSTORE 32 0 MSTORE "
        "32 MLOAD 32 LT @two JUMPI 96 0 RETURN :two 128 0 RETURN")
WORDS = path(0, {"list": 1, "size": 2})
LONG_PLACES = {"name": {"entry": 0, "field": 0, "part": "head"}, "name.words": {"entry": 1, "field": 0, "part": "long"}}


class Same(list):
    """A change that is no fault: the contract has to verify with it as well."""
    harmless = True


def also(*new):
    return Same([entries(*new)])


GRID = path(1, {"row": 2, "size": 2}, ROW(2))
BOOK = {"hashed": 0, "widths": [32, 32], "fields": 1}


CASES = {
    # Direct coordinates and native hashes coexist. A bad interval must fail even when this method never visits it.
    "native grid": Case("relation grid(bool, bool): uint256\n  relation book(address, address): uint256\n  state last: uint256",
                        "put(bool,bool,uint256)", "grid(who, to) = n",
                        f"{BIT} 36 CALLDATALOAD 1 SHR @fail JUMPI 68 CALLDATALOAD {WHO} 1 SHL 36 CALLDATALOAD ADD 1 ADD SSTORE",
                        [GRID, BOOK, {"scalar": [5]}], {"grid": place(0), "book": place(1), "last": place(2)}, {
        "coordinates reversed": (f"{WHO} 1 SHL 36 CALLDATALOAD ADD", f"36 CALLDATALOAD 1 SHL {WHO} ADD"),
        "row alias": entries(path(1, ROW(2), ROW(2)), BOOK, {"scalar": [5]}),
        "last element overlaps scalar": entries(GRID, BOOK, {"scalar": [4]}),
        "row touches hash region": entries(path(2**161-3, {"row": 2, "size": 2}, ROW(2)), BOOK, {"scalar": [5]}),
        "native hashes with a hash link": entries(GRID, BOOK, path(5, {"hash": True})),
        "duplicate native tag": entries(GRID, BOOK, BOOK | {"widths": []})}),
    # A mapping of Solidity beside a word at a small slot.
    "mapping": Case(UNITS, CREDIT, CREDITS, f"{SMALL} {add(hashed(WHO, 1))} {LAST}", [ONE, {"scalar": [0]}],
                    {"units": place(0), "last": place(1)}, {
        "the slot is hashed before the key": (hashed(WHO, 1), hashed(1, WHO)),
        "only the key is hashed": ("64 0 KECCAK", "32 0 KECCAK"),
        "the root of no table": (hashed(WHO, 1), hashed(WHO, 2)),
        "the word behind the entry": ("64 0 KECCAK", "64 0 KECCAK 1 ADD"),
        "one more word is written behind the entry": (LAST, f"{LAST} 1 {hashed(WHO, 1)} 1 ADD SSTORE"),
        "one more word is written at a small slot": (LAST, f"{LAST} 1 7 SSTORE"),
        "the entry of another account": (hashed(WHO, 1), hashed("CALLER", 1)),
        "a number at the slot of a known entry": [(LAST, f"{WHO} {KNOWN} SSTORE"), entries(ONE, {"scalar": [KNOWN]})],
        "a mapping at the slot of a known entry": [(hashed(WHO, 1), hashed(WHO, KNOWN)), entries(path(KNOWN, KEY), {"scalar": [0]})],
        "a key with bits that an address does not have": (SMALL, ""),
        "a record longer than 2^16 slots": [("64 0 KECCAK", f"64 0 KECCAK {2**16} ADD"), entries(path(1, KEY, fields=2**16 + 1), {"scalar": [0]}, units=place(0, 2**16))],
        "a record of 2^16 slots": Same([("64 0 KECCAK", f"64 0 KECCAK {2**16 - 1} ADD"), entries(path(1, KEY, fields=2**16), {"scalar": [0]}, units=place(0, 2**16 - 1))]),
        "the layout of Vyper": entries(path(1, SLOT), {"scalar": [0]}),
        "both orders in one layout": entries(ONE, {"scalar": [0]}, path(5, SLOT)),
        "a table of ours beside it": entries(ONE, {"scalar": [0]}, {"hashed": 3, "widths": [32], "fields": 1}),
        "the small word where the mapping has its root": entries(ONE, {"scalar": [1]}),
        "keys of one byte": entries(path(1, {"map": "key-slot", "key": 1}), {"scalar": [0]})}),
    "mapping of Vyper": Case(UNITS, CREDIT, CREDITS, f"{SMALL} {add(hashed(1, WHO))} {LAST}", [path(1, SLOT), {"scalar": [0]}],
                             {"units": place(0), "last": place(1)}, {
        "the key is hashed before the slot": (hashed(1, WHO), hashed(WHO, 1)),
        "the layout of Solidity": entries(ONE, {"scalar": [0]})}),
    # A mapping in a mapping: the first hash stands inside the second one.
    "nested mapping": Case("relation given(address, address): uint256", "give(address,address,uint256)",
                           "require given(who, to) + n < 2^256\n    given(who, to) += n",
                           f"{SMALL} 36 CALLDATALOAD 160 SHR @fail JUMPI {add(hashed(WHO, 1) + ' 32 MSTORE 36 CALLDATALOAD 0 MSTORE 64 0 KECCAK', '68 CALLDATALOAD')}",
                           [path(1, KEY, KEY)], {"given": place(0)}, {
        "the second key twice": (f"{WHO} 0 MSTORE 1 32", "36 CALLDATALOAD 0 MSTORE 1 32"),
        "one mapping only": entries(path(1, KEY)),
        "a word added to the first hash": ("64 0 KECCAK 32 MSTORE", "64 0 KECCAK 1 ADD 32 MSTORE")}),
    # A record behind a mapping, at the root that ERC-7201 names.
    "record": Case("relation units(address): uint256\n  relation times(address): uint256", CREDIT,
                   "require units(who) + n < 2^256\n    units(who) += n\n    times(who) = now",
                   f"{SMALL} {add(hashed(WHO, ERC7201))} TIMESTAMP {hashed(WHO, ERC7201)} 1 ADD SSTORE", [path(NAMED, KEY, fields=2)],
                   {"units": place(0), "times": place(0, 1)}, {
        "the wrong field": ("1 ADD SSTORE", "2 ADD SSTORE"),
        "the fields change places": lambda h: h["places"].update(units=place(0, 1), times=place(0, 0)),
        "the root without its name": entries(path(ERC7201, KEY, fields=2)),
        "the root of another name": entries(path({"erc7201": "example.other"}, KEY, fields=2)),
        "the same name in another form": entries(path({"erc1967": "example.main"}, KEY, fields=2)),
        "another name beside it": also(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example.near", "plus": 7}]}),
        "a long name of small letters": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example." * 7 + "of.names"}]}),
        "a name of 32 signs for ERC-1967": entries(path(NAMED, KEY, fields=2), {"scalar": [{"erc1967": "example.proxy." + "x" * 18}]}),
        "the slot of old ZeppelinOS proxies": also(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "org.zeppelinos.proxy.implementation"}]}),
        "a long text beside the old one": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "org.zeppelinos.proxy.implementation2"}]}),
        "a number too far behind a name": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example.near", "plus": 2**16}]}),
        "a name of 31 signs": also(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example.proxy." + "x" * 17}]}),
        "a long name for ERC-7201": also(path(NAMED, KEY, fields=2), {"scalar": [{"erc7201": "example." * 7 + "of.names"}]}),
        "one name twice": entries(path(NAMED, KEY, fields=2), {"scalar": [{"erc1967": "example.main"}]}),
        "a name with a sign that nobody can print": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example\n"}]}),
        "a name that could be a key and a hash": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "Example!" * 8}]}),
        "a number far behind a name": entries(path(NAMED, KEY, fields=2), {"scalar": [{"keccak": "example.far", "plus": 2**33}]}),
        "two ways to one word": entries(path(NAMED, KEY), path(NAMED, KEY), units=place(0), times=place(1))}),
    # An array of a fixed size: element i lies i words behind the first one. The type of the key bounds the index.
    "array": Case("relation items(bool): uint256", PUT, "items(who) = n", f"{BIT} {PUT_AT(f'{WHO} 1 ADD')}",
                  [path(1, ROW(2))], {"items": place(0)}, {
        "an index beyond the array": entries(path(1, ROW(1))),
        "a small word on the last place of the array": entries(path(1, ROW(2)), {"scalar": [2]}),
        "an index without a bound": (BIT, ""),
        "two words for each element": (f"{WHO} 1 ADD", f"{WHO} 2 MUL 1 ADD"),
        "an array of two words for each element": entries(path(1, {"row": 2, "size": 2}))}),
    # An element of an array at a slot that the code names by its number: the index comes out of the number.
    "array, one element": Case("relation items(bool): uint256", PUT, "items(true) = n", f"{BIT} {PUT_AT('2')}",
                               [path(1, ROW(2))], {"items": place(0)}, {
        "the other element": (PUT_AT("2"), PUT_AT("1")),
        "behind the array": (PUT_AT("2"), PUT_AT("3")),
        "an array of two words for each element": entries(path(1, {"row": 2, "size": 2}))}),
    # A table of two dimensions: element (i, j) lies 2i + j words behind the first one.
    "array of two dimensions": Case("relation grid(bool, bool): uint256", "put(bool,bool,uint256)", "grid(who, to) = n",
                                    f"{BIT} 36 CALLDATALOAD 1 SHR @fail JUMPI 68 CALLDATALOAD {WHO} 2 MUL 36 CALLDATALOAD ADD 1 ADD SSTORE",
                                    [path(1, {"row": 2, "size": 2}, ROW(2))], {"grid": place(0)}, {
        "the indices in the other order": Same([(f"{WHO} 2 MUL 36 CALLDATALOAD ADD", f"36 CALLDATALOAD {WHO} 2 MUL ADD")]),
        "the indices exchanged": (f"{WHO} 2 MUL 36 CALLDATALOAD ADD", f"{WHO} 36 CALLDATALOAD 2 MUL ADD"),
        "one dimension": entries(path(1, {"row": 2, "size": 4}))}),
    # An array of a fixed size for a table whose key is any number: an invariant makes it zero from the length on.
    "array with an invariant": Case("entity Item(i: uint256) { value: uint256 }\n  invariant each r: Item, r < 2 || r.value == 0",
                                    "put(uint256,uint256)", "require who < 2\n    Item(who).value = n",
                                    f"2 {WHO} LT ISZERO @fail JUMPI {PUT_AT(f'{WHO} 1 ADD')}", [path(1, ROW(2))], {"Item.value": place(0)}, {
        "the code accepts one key more": (f"2 {WHO} LT", f"3 {WHO} LT"),
        "no test of the index": (f"2 {WHO} LT ISZERO @fail JUMPI", ""),
        "an array shorter than the invariant": entries(path(1, ROW(1))),
        "a longer array": Same([entries(path(1, ROW(3)))]),
    }),
    # The same, but no invariant says that the table is zero behind the array.
    "array without an invariant": Case("entity Item(i: uint256) { value: uint256 }", "put(uint256,uint256)",
                                       "require who < 2\n    Item(who).value = n",
                                       f"2 {WHO} LT ISZERO @fail JUMPI {PUT_AT(f'{WHO} 1 ADD')}", [path(1, ROW(2))],
                                       {"Item.value": place(0)}, {}),
    # A string of at most 31 bytes in the slot as Solidity keeps it.
    "short string": Case("state name: String[31]", "name()", "external view name() = name", TEXT, [{"scalar": [0]}],
                         {"name": {"entry": 0, "field": 0, "part": "head"}}, {
        "the length byte as it is": ("255 AND 1 SHR", "255 AND"),
        "the length byte kept in the word": ("SWAP1 255 NOT AND", "SWAP1"),
        "the form of our own strings": moved("name", part=None),
        # core-audit: a valid state never holds the odd mark of a long string, so the test for it may go.
        "no test for the mark of a long string": Same([("DUP1 1 AND @fail JUMPI ", "")]),
    }),
    # core-audit: the slot of the string is whole; a value packed into its lowest or highest byte would share bits with it.
    "short string beside a flag": Case("state name: String[31]\n  state flag: bool", "name()", "external view name() = name", TEXT,
                                       [{"scalar": [0]}, {"scalar": [1]}],
                                       {"name": {"entry": 0, "field": 0, "part": "head"}, "flag": place(1)}, {
        "the flag in the byte of the length": moved("flag", entry=0, shift=0),
        "the flag in the first byte of the string": moved("flag", entry=0, shift=248),
    }),
    "short string written": Case("state name: String[31]", "put(string)", "external put(text: String[31]) {\n    name = text\n  }",
                                 SAY, [{"scalar": [0]}], {"name": {"entry": 0, "field": 0, "part": "head"}}, {
        "the bytes behind the end kept": ("0 NOT DUP3 3 SHL SHR NOT AND", ""),
        "the length not doubled": ("1 SHL ADD", "ADD"),
        "a string of 32 bytes accepted": ("31 LT", "32 LT"),
        # core-audit: the bytes of an older, longer string stay behind a shorter one.
        "old bytes of a longer string kept": ("SWAP1 1 SHL ADD 0 SSTORE", "SWAP1 1 SHL ADD 0 SLOAD 255 NOT AND OR 0 SSTORE"),
        "a short string marked as long": ("SWAP1 1 SHL ADD 0 SSTORE", "SWAP1 1 SHL ADD 1 OR 0 SSTORE"),
    }),
    "empty loop in the constructor": Case(UNITS, CREDIT, CREDITS, f"{SMALL} {add(hashed(WHO, 1))} {LAST}", [ONE, {"scalar": [0]}],
                                          {"units": place(0), "last": place(1)}, {
        "a constructor that clears one word behind the hash": ("0 SLOAD ADD", "1 ADD"),
    }, init=EMPTY),
    # A string that may be longer than 31 bytes needs more than its slot.
    "string of 32 bytes in its slot": Case("state name: String[32]", "name()", "external view name() = name", TEXT, [{"scalar": [0]}],
                                           {"name": {"entry": 0, "field": 0, "part": "head"}}, {}),
    "long string": Case("state name: String[64]", "name()", "external view name() = name", LONG, [{"scalar": [0]}, WORDS],
                        LONG_PLACES, {
        "the first word twice": ("1 ADD SLOAD 96", "0 ADD SLOAD 96"),
        "the words behind the slot itself": ("0 0 MSTORE 32 0 KECCAK", "0"),
        "the length of a long string halved twice": (":long 1 SHR", ":long 2 SHR"),
        "a list of one word": entries({"scalar": [0]}, path(0, {"list": 1, "size": 1})),
        # The words run on into other slots only behind the list, and there the layout has no cell.
        "the word behind the last one": ("1 ADD SLOAD 96", "2 ADD SLOAD 96"),
        # A list without a size has 2^64 elements: the bound for collisions counts them all.
        "a list of 2^64 words": also({"scalar": [0]}, path(0, {"list": 1})),
        # core-audit: the words of a long string have one key more than their table, the index of the word, and nothing else.
        "the words in the slot of the head": moved("name.words", entry=0),
        "the words a byte higher in their slots": moved("name.words", shift=8),
        "the words twice and no head": moved("name", part="long"),
        "a mapping behind the words": entries({"scalar": [0]}, path(0, {"list": 1, "size": 2}, KEY)),
    }),
    "long string written": Case("state name: String[64]", "put(string)", "external put(text: String[64]) {\n    name = text\n  }",
                                WRITE, [{"scalar": [0]}, WORDS], LONG_PLACES, {
        "the second word of a short string kept": ("0 SWAP1 1 ADD SSTORE", "POP"),
        "the bytes behind the end of a long string kept": ("0 NOT 32 DUP4 SUB 3 SHL SHR NOT AND SWAP1 POP", "SWAP1 POP"),
        "a long string with an even head": ("DUP1 1 SHL 1 ADD 0 SSTORE", "DUP1 1 SHL 0 SSTORE"),
        "a string of 32 bytes kept in its slot": ("DUP1 32 GT", "DUP1 33 GT"),
        "a string of 31 bytes in the long form": ("DUP1 32 GT", "DUP1 31 GT"),
        # A long string of one word over one of two leaves the second word as it was.
        "a string of 32 bytes leaves the old second word": [("1 ADD SWAP2", "1 ADD DUP2 32 EQ @skip JUMPI SWAP2"),
                                                            ("STOP :short", "STOP :skip STOP :short")],
        "the words of a short string kept": ("0 0 MSTORE 32 0 KECCAK 0 DUP2 SSTORE 0 SWAP1 1 ADD SSTORE", ""),
        "a word that is not zero behind a short string": ("KECCAK 0 DUP2 SSTORE", "KECCAK 1 DUP2 SSTORE"),
        "the words behind the hash of another slot": entries({"scalar": [0]}, path(1, {"list": 1, "size": 2})),
    }),
    "string of Vyper written": Case("state name: String[64]", "put(string)", "external put(text: String[64]) {\n    name = text\n  }",
                                    VYPER, [{"scalar": [0, 1, 2]}], VYPER_PLACES, {
        "the words behind a shorter string kept, as Vyper does": (":short 0 2 SSTORE", ":short"),
        "the bytes behind the end kept": ("0 NOT DUP3 3 SHL SHR NOT AND 1 SSTORE", "1 SSTORE"),
        "the form of Solidity": [moved("name.length", part="head")],
    }),
    # A list of Solidity: element i lies i words behind the hash of its slot.
    "list": Case("relation items(bool): uint256", PUT, "items(who) = n", f"{BIT} {PUT_AT(f'2 0 MSTORE 32 0 KECCAK {WHO} ADD')}",
                 [path(2, {"list": 1})], {"items": place(0)}, {
        "the index first": Same([(f"32 0 KECCAK {WHO} ADD", f"{WHO} 32 0 KECCAK ADD")]),
        "the list hashed with another word": ("2 0 MSTORE 32 0 KECCAK", "2 0 MSTORE 64 0 KECCAK"),
        "the hash of another slot": ("2 0 MSTORE", "3 0 MSTORE"),
        "an index without a bound": (BIT, ""),
        "a list of records": entries(path(2, {"list": 2})),
        "a mapping where the list is": entries(path(2, KEY))}),
    # The same list, with the hash of its slot as a constant in the code, as solc's optimiser leaves it. The layout names the input
    # of that hash, and Lean computes its keccak.
    "list behind a constant": Case("relation items(bool): uint256", PUT, "items(who) = n", f"{BIT} {PUT_AT(f'{LIST_AT} {WHO} ADD')}",
                 [path(2, {"list": 1})], {"items": place(0)}, {
        "nothing named": naming(),
        "the input of another slot": naming({"words": [3]}),
        "the input twice": naming({"words": [2]}, {"words": [2]}),
        "the input twice, once as bytes": naming({"words": [2]}, {"bytes": "0x" + (2).to_bytes(32).hex()}),
        "a hash beside the input": naming({"words": [2], "keccak": hex(LIST_AT)}),
        "a named input whose keccak is the slot of a number": [naming({"words": [2]}, {"text": "example.near"}),
                                                               entries(path(2, {"list": 1}), {"scalar": [{"keccak": "example.near"}]})],
        "the constant one word higher": (f"{LIST_AT} {WHO}", f"{LIST_AT + 1} {WHO}"),
        "the input with another word": naming({"words": [2, 0]}),
        # core-audit: a number where the code writes the element of `true`, and a number that the record behind a named input
        # reaches from below, not at its first slot.
        "a number in the list behind the named input": entries(path(2, {"list": 1}), {"scalar": [LIST_AT + 1]}),
        "a named input whose record reaches the slot of a number": [naming({"words": [2]}, {"text": "example.near"}),
            entries(path(2, {"list": 1}), {"scalar": [{"keccak": "example.near", "plus": 7}]})],
        "a name beside it": Same([naming({"words": [2]}, {"text": "example.near"})])}, named=[{"words": [2]}]),
    # A list of Solidity with its length in slot 0: an invariant makes every element behind the length zero, and the type of the
    # length bounds it.
    "list with a length": Case(f"state length: uint64\n  {ITEM}", "push(uint256)", PUSH.format(64), PUSHED.format(64),
                               [{"scalar": [0]}, path(0, {"list": 1})], {"length": place(0), "Item.value": place(1)}, {
        "an element behind the length": ("32 0 KECCAK ADD", "32 0 KECCAK ADD 1 ADD"),
        "a list shorter than the type of the length": entries({"scalar": [0]}, path(0, {"list": 1, "size": 2**63})),
    }),
    "list of 2^32 elements": Case(f"state length: uint32\n  {ITEM}", "push(uint256)", PUSH.format(32), PUSHED.format(32),
                                  [{"scalar": [0]}, path(0, {"list": 1, "size": 2**32})], {"length": place(0), "Item.value": place(1)}, {}),
    # The IR pipeline of solc refuses to push onto a list of 2^64 elements, whatever the type of the length: an invariant about the
    # length bounds it then.
    "list whose length an invariant bounds": Case(f"state length: uint256\n  invariant length < 2^64\n  {ITEM}", "push(uint256)",
                                                  PUSH.format(64), PUSHED.format(64), [{"scalar": [0]}, path(0, {"list": 1})],
                                                  {"length": place(0), "Item.value": place(1)}, {
        "an element behind the length": ("32 0 KECCAK ADD", "32 0 KECCAK ADD 1 ADD"),
        "a list shorter than the invariant": entries({"scalar": [0]}, path(0, {"list": 1, "size": 2**63})),
    }),
    "list whose length is at most a number": Case(f"state length: uint256\n  invariant length <= 2^64 - 1\n  {ITEM}", "push(uint256)",
                                                  PUSH.format(64), PUSHED.format(64), [{"scalar": [0]}, path(0, {"list": 1})],
                                                  {"length": place(0), "Item.value": place(1)}, {}),
    "list whose invariant allows more than its room": Case(f"state length: uint256\n  invariant length < 2^65\n  {ITEM}",
                                                           "push(uint256)", PUSH.format(65), PUSHED.format(65),
                                                           [{"scalar": [0]}, path(0, {"list": 1})],
                                                           {"length": place(0), "Item.value": place(1)}, {}),
    "list whose invariant the code breaks": Case(f"state length: uint256\n  invariant length < 2^64\n  {ITEM}", "push(uint256)",
                                                 PUSH.format(65), PUSHED.format(65), [{"scalar": [0]}, path(0, {"list": 1})],
                                                 {"length": place(0), "Item.value": place(1)}, {}),
    "list of a long length without a bound": Case(f"state length: uint256\n  {ITEM}", "push(uint256)", PUSH.format(64),
                                                  PUSHED.format(64), [{"scalar": [0]}, path(0, {"list": 1})],
                                                  {"length": place(0), "Item.value": place(1)}, {}),
    "list without an invariant": Case("state length: uint64\n  entity Item(i: uint256) { value: uint256 }", "push(uint256)",
                                      PUSH.format(64), PUSHED.format(64), [{"scalar": [0]}, path(0, {"list": 1})],
                                      {"length": place(0), "Item.value": place(1)}, {}),
    # A list of records with two words: the second word of element i.
    "list of records": Case("relation times(bool): uint256", PUT, "times(who) = n",
                            f"{BIT} {PUT_AT(f'2 0 MSTORE 32 0 KECCAK {WHO} 1 SHL ADD 1 ADD')}",
                            [path(2, {"list": 2}, fields=2)], {"times": place(0, 1)}, {
        "the index multiplied": Same([("1 SHL ADD", "2 MUL ADD")]),
        "the index multiplied from the left": Same([("1 SHL ADD", "2 SWAP1 MUL ADD")]),
        "the first word": ("1 SHL ADD 1 ADD", "1 SHL ADD"),
        "a stride of one": ("1 SHL ADD 1 ADD", "ADD 1 ADD"),
        "records of one word": entries(path(2, {"list": 1}, fields=2))}),
    # Two values in one word behind a mapping.
    "packed record": Case("relation units(address): uint128\n  relation times(address): uint64", "mark(address,uint256)",
                          "require n < 2^64\n    times(who) = n",
                          f"{SMALL} 36 CALLDATALOAD 64 SHR @fail JUMPI {hashed(WHO, 1)} DUP1 SLOAD {(2**64 - 1) << 128} NOT AND "
                          "36 CALLDATALOAD 128 SHL OR SWAP1 SSTORE", [ONE],
                          {"units": place(0), "times": place(0, 0, 128)}, {
        "the other value is lost": (f"SLOAD {(2**64 - 1) << 128} NOT AND", "POP 0"),
        "the value moves by one bit": ("128 SHL", "129 SHL"),
        "bits that no table has": ("128 SHL OR", f"128 SHL OR {1 << 255} OR"),
        "the lowest bit of the other value flips": ("128 SHL OR", "128 SHL OR 1 XOR"),
        "the highest bit of the other value flips": ("128 SHL OR", f"128 SHL OR {1 << 127} XOR"),
        "the other value kept by another mask": Same([(f"{(2**64 - 1) << 128} NOT AND", f"{2**128 - 1} {(2**64 - 1) << 192} OR AND")]),
        "values that overlap": moved("times", shift=100),
        "a value that begins too late": moved("times", shift=200),
        "both values at bit zero": moved("times", shift=0)}),
}


# Contracts that have to be refused as they are.
REFUSED = {"array without an invariant", "string of 32 bytes in its slot", "list without an invariant",
           "list whose invariant allows more than its room", "list of a long length without a bound",
           "list whose invariant the code breaks"}


def package(case, folder, fault=None):
    """Writes the package of a case, with its fault if there is one."""
    body, init, changes = case.body, case.init, []
    for x in fault if isinstance(fault, list) else [fault] if fault else []:
        if isinstance(x, tuple) and x[0] in body:
            body = body.replace(*x)
        elif isinstance(x, tuple):
            assert x[0] in init, f"neither the body nor the constructor has {x[0]}"
            init = init.replace(*x)
        else:
            changes.append(x)
    runtime = assembled(method(case.signature, body))
    first = assembled(init) if init else b""
    # PUSH2 n DUP1 PUSH2 start RETURNDATASIZE CODECOPY RETURNDATASIZE RETURN
    start = first + b"\x61" + len(runtime).to_bytes(2) + b"\x80\x61" + (len(first) + 11).to_bytes(2) + b"\x3d\x39\x3d\xf3"
    creation = start + runtime
    folder.mkdir(parents=True)
    source = folder / "Store.hence"
    source.write_text(case.source)

    def about(b):
        return {"size": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    hints = {"format": "hence-core-hints/1", "name": "Store", "runtime": about(runtime),
             "creation": about(creation) | {"runtimeOffset": len(start), "argsOffset": len(creation)},
             "layout": {"entries": json.loads(json.dumps(case.entries)), "tagBytes": 32, "fieldBits": 0} | ({"named": case.named} if case.named else {}),
             "places": json.loads(json.dumps(case.places)),
             "methods": [{"name": case.signature.partition("(")[0], "signature": case.signature, "gas": {"max": 90_000}}],
             "idle": 1000, "cuts": [], "loops": [], "functions": [], "calls": [], "lines": []}
    for change in changes:
        change(hints)
    out = folder / "package"
    out.mkdir()
    (out / "source.hence").write_text(core.joined(source))
    (out / "abi.json").write_text(core.interface(source))
    (out / "creation.hex").write_text(f"0x{creation.hex()}\n")
    (out / "runtime.hex").write_text(f"0x{runtime.hex()}\n")
    (out / "hints.json").write_text(json.dumps(hints))
    return source, out


def said(source, out):
    try:
        core.verify(source, out, core.BLOCK)
    except core.Rejected as exc:
        row = (exc.open or [{}])[0]
        return exc.reason, f"{row.get('path')}: {' '.join(str(row.get('goal')).split())}"
    except ValueError as exc:
        return "hints", str(exc)
    return None, ""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("name", nargs="?", default="")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    core.tactics("compiled")
    if not core.compiled:
        sys.exit("no compiled tactics for this build: python3 -B scripts/core_native.py")
    todo = [(name, fault, how) for name, case in CASES.items() if args.name in name for fault, how in [("as it is", None), *case.faults.items()]]
    with TemporaryDirectory(prefix="hence-layouts-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def one(k):
            name, fault, how = todo[k]
            reason, row = said(*package(CASES[name], Path(tmp) / str(k), how))
            refused = name in REFUSED and how is None
            right = (reason is None if how is None or getattr(how, "harmless", False) else reason in ("condition", "layout", "gas", "hints")) != refused
            print(f"{'ok   ' if right else 'WRONG'} {name}, {fault}: {reason or 'verified'} {row[:170]}", flush=True)
            return right
        rows = list(pool.map(one, range(len(todo))))
    print(f"{len(rows)} packages, {rows.count(False)} wrong")
    return rows.count(False) > 0 or not rows


if __name__ == "__main__":
    sys.exit(main())
