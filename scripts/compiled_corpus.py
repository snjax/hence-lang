#!/usr/bin/env python3
"""Contracts that solc and Vyper compiled: the bytes, and what their compilers say about them.

    compiled_corpus.py build [NAME ...]    compiles the matrix and writes tests/compiled
    compiled_corpus.py check               compares every file with the manifest, and with a new build where the compiler is here
    compiled_corpus.py run                 creates every contract on a local Anvil and makes the same calls to all builds
    compiled_corpus.py fetch               gets the compilers of the matrix that are missing

tests/compiled/<contract>/<build>/ has runtime.hex, creation.hex (without arguments) and build.json. The bytes are what a
proof is about. Everything in build.json is a hint, since nobody has to believe a compiler.

The compilers are looked for in ~/.cache/hence/compilers (HENCE_COMPILERS names another folder), solc also in ~/.svm."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "tests/compiled"
COMPILERS = Path(os.environ.get("HENCE_COMPILERS", Path.home() / ".cache/hence/compilers"))
RELEASES = "https://binaries.soliditylang.org/linux-amd64/"

# The contracts, with the constructor's arguments for `run`. "Token" there is the address of a token made before.
CONTRACTS = {"Counter": [], "Packed": [], "Token": [10**24], "Purse": [], "Owned": [30], "Lists": [], "Text": [],
             "Figures": [], "Vault": ["Token"], "Pool": ["Token"], "Grid": [], "Plain": [], "Named": [], "Late": [], "Loops": [], "Tiers": [], "Echo": [],
             "Roles": []}
RUNS = (None, 200, 10**6)
# Version, folder of the sources, EVM (the compiler's own default or the last one that it knew well), via IR, optimiser runs.
SOLIDITY = [(version, folder, evm, ir, runs) for version, folder, evm, irs in (
    ("0.4.24", "solidity-0.4", "byzantium", (False,)), ("0.5.17", "solidity-0.5", "istanbul", (False,)),
    ("0.6.12", "solidity-0.5", "istanbul", (False,)), ("0.7.6", "solidity-0.5", "istanbul", (False,)),
    ("0.8.4", "solidity-0.8", "istanbul", (False,)), ("0.8.13", "solidity-0.8", "london", (False, True)),
    ("0.8.19", "solidity-0.8", "paris", (False, True)), ("0.8.26", "solidity-0.8", "cancun", (False, True)),
    ("0.8.36", "solidity-0.8", "cancun", (False, True))) for ir in irs for runs in RUNS
    # Without the optimiser these two find the stack too deep for most contracts as soon as they go through the IR.
    if not (ir and runs is None and version in ("0.8.13", "0.8.19"))]
# Version, Python that it runs on, folder of the sources, EVM, through Venom, optimisation.
VYPERS = [("0.2.16", "3.8", "vyper-0.2", "istanbul", False, "gas"),
          ("0.3.7", "3.11", "vyper-0.3", "paris", False, "none"), ("0.3.7", "3.11", "vyper-0.3", "paris", False, "gas"),
          *(("0.3.10", "3.11", "vyper-0.3", "shanghai", False, x) for x in ("none", "gas", "codesize")),
          *(("0.4.3", "3.12", "vyper-0.4", "cancun", False, x) for x in ("none", "gas", "codesize")),
          ("0.4.3", "3.12", "vyper-0.4", "cancun", True, "gas")]

# Vyper 0.3.7 reserves the name `add`, which is a method of Packed.
ABSENT = {("Packed", "0.3.7")}


def tool(make, version):
    """The path of a compiler."""
    if make is vyper:
        return COMPILERS / f"vyper-{version}/bin/vyper"
    installed = Path.home() / f".svm/{version}/solc-{version}"
    return installed if installed.exists() else COMPILERS / f"solc-{version}"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def solidity(name, version, folder, evm, ir, runs):
    source = f"{folder}/{name}.sol"
    text = (FOLDER / "sources" / source).read_text()
    settings = {"evmVersion": evm, **({"viaIR": True} if ir else {}), "optimizer": {"enabled": runs is not None, "runs": runs or 200},
                "outputSelection": {"*": {"*": ["abi", "metadata", "storageLayout", "evm.bytecode", "evm.deployedBytecode",
                                                "evm.methodIdentifiers"]}}}
    asked = {"language": "Solidity", "sources": {source: {"content": text}}, "settings": settings}
    said = subprocess.run([tool(solidity, version), "--standard-json"], input=json.dumps(asked),
                          text=True, capture_output=True, check=True)
    out = json.loads(said.stdout)
    if errors := [e["formattedMessage"] for e in out.get("errors", []) if e["severity"] == "error"]:
        raise RuntimeError(f"{source}: {errors[0]}")
    c = out["contracts"][source][name]
    code, made = c["evm"]["deployedBytecode"], c["evm"]["bytecode"]
    part = lambda x: {"sourceMap": x.get("sourceMap", ""), "functions": x.get("functionDebugData", {}),
                      "linkReferences": x.get("linkReferences", {}),
                      # What a source index of the map means that is not in `sources`.
                      "generated": [{"id": g["id"], "name": g["name"]} for g in x.get("generatedSources", [])]}
    settings = {k: v for k, v in settings.items() if k != "outputSelection"}
    return f"solc-{version}-{'ir' if ir else 'legacy'}-{'off' if runs is None else runs}", code["object"], made["object"], {
        "language": "Solidity", "compiler": {"name": "solc", "version": json.loads(c["metadata"])["compiler"]["version"]},
        "settings": settings, "sources": {"0": source}, "abi": c["abi"],
        **({"interfaces": others} if (others := {k: v["abi"] for k, v in out["contracts"][source].items() if k != name}) else {}),
        "methods": c["evm"]["methodIdentifiers"], "storageLayout": c.get("storageLayout"),
        "runtime": {**part(code), "immutables": code.get("immutableReferences", {})}, "creation": part(made)}


def vyper(name, version, python, folder, evm, venom, level):
    source = f"{folder}/{name}.vy"
    # Before 0.3.10 there was one switch, off or on, and 0.2.16 has none.
    old = tuple(map(int, version.split("."))) < (0, 3, 10)
    command = [tool(vyper, version), "--evm-version", evm,
               *((["--no-optimize"] if level == "none" else []) if old else ["--optimize", level]),
               *(["--experimental-codegen"] if venom else []), "-f", "combined_json", source]
    said = subprocess.run(command, cwd=FOLDER / "sources", text=True, capture_output=True)
    if said.returncode:
        raise RuntimeError(f"{source}: {said.stderr.strip()[-600:]}")
    out = json.loads(said.stdout)
    c = next(v for k, v in out.items() if k != "version")
    maps = ("pc_pos_map", "pc_jump_map", "error_map")
    printed, creation = c["bytecode_runtime"][2:], c["bytecode"][2:]
    runtime = installed(creation) if version.startswith("0.4.") else printed
    others = declared((FOLDER / "sources" / source).read_text())
    # Through Venom, Vyper 0.4.3 can print another runtime than the one in its creation code. Its map is of no use then.
    said_maps = c.get("source_map_runtime", {}) if runtime == printed else {}
    return f"vyper-{version}-{'venom' if venom else 'legacy'}-{level}", runtime, creation, {
        "language": "Vyper", "compiler": {"name": "vyper", "version": out["version"]},
        "settings": {"evmVersion": evm, "optimize": level, "experimentalCodegen": venom}, "sources": {"0": source},
        # A selector is printed as a number there, without its leading zeros, and 0.3 lists the constructor too.
        "abi": c["abi"], "methods": {k: v[2:].zfill(8) for k, v in c["method_identifiers"].items()
                                      if not k.startswith("__")},
        **({"interfaces": others} if others else {}),
        "storageLayout": c.get("layout"), "runtime": {k: said_maps.get(k) for k in maps},
        "creation": {k: c["source_map"].get(k) for k in maps}}


def declared(text):
    """The interfaces that a source of Vyper declares, name -> ABI. The compiler does not print them."""
    def word(name, type_):
        return {"name": name, "type": re.sub(r"^(String|Bytes)\[\d+\]$", lambda m: m[1].lower(), type_)}
    out = {}
    for name, body in re.findall(r"^interface (\w+):\n((?:[ \t]+.*\n)+)", text, re.M):
        out[name] = [{"type": "function", "name": f, "stateMutability": kind, "outputs": [word("", back)] if back else [],
                      "inputs": [word(*re.split(r":\s*", a.strip())) for a in args.split(",") if a.strip()]}
                     for f, args, back, kind in re.findall(r"def (\w+)\((.*?)\)(?: -> ([^:]+))?: (\w+)", body)]
    return out


def installed(creation):
    """The runtime inside the creation code of Vyper 0.4: it stands before the CBOR data, which has its length."""
    code = bytes.fromhex(creation)
    data = code[-int.from_bytes(code[-2:], "big"):]
    if data[:3] != b"\x85\x58\x20" or data[35] != 0x19:
        raise RuntimeError("the creation code does not end with the data of Vyper 0.4")
    end = len(code) - len(data)
    return code[end - int.from_bytes(data[36:38], "big"):end].hex()


def trailer(code):
    """The length of the CBOR data that solc puts behind the code, with its two bytes of length. 0 if there is none."""
    n = int.from_bytes(code[-2:], "big") + 2
    return n if n < len(code) and code[-n] >> 4 == 0xA and re.search(rb"solc|bzzr|ipfs", code[-n:]) else 0


def opcodes(code):
    """The opcodes that can run. Behind a jump or an end nothing runs before the next JUMPDEST, and there both
    compilers keep their data."""
    seen, i, live = set(), 0, True
    while i < len(code):
        live = live or code[i] == 0x5B
        if live:
            seen.add(code[i])
            live = code[i] not in (0x00, 0x56, 0xF3, 0xFD, 0xFE, 0xFF)
        i += 1 + (code[i] - 0x5F if 0x60 <= code[i] <= 0x7F else 0)
    return "".join(f"{x:02x}" for x in sorted(seen))


def matrix(names):
    for name in names or CONTRACTS:
        for make, rows in ((solidity, SOLIDITY), (vyper, VYPERS)):
            for row in rows:
                if (FOLDER / "sources" / row[1 if make is solidity else 2] / f"{name}.{'sol' if make is solidity else 'vy'}").exists() \
                        and (name, row[0]) not in ABSENT:
                    yield name, make, row


def files(name, made):
    """The folder of a build, its three files, and its line in the manifest."""
    build, runtime, creation, facts = made
    code = bytes.fromhex(runtime)
    source = (FOLDER / "sources" / facts["sources"]["0"]).read_bytes()
    out = {"runtime.hex": runtime + "\n", "creation.hex": creation + "\n",
           "build.json": json.dumps({"contract": name, "build": build, **facts}, separators=(",", ":")) + "\n"}
    return f"{name}/{build}", out, {
        "compiler": f"{facts['compiler']['name']} {facts['compiler']['version']}", "settings": facts["settings"],
        "source": facts["sources"]["0"], "sourceSha256": sha(source), "runtimeBytes": len(code),
        "metadataBytes": trailer(code), "opcodes": opcodes(code[:len(code) - trailer(code)]),
        "sha256": {k: sha(v.encode()) for k, v in out.items()}}


def build(names):
    path = FOLDER / "manifest.json"
    known = json.loads(path.read_text())["builds"] if path.exists() else {}
    for name, make, row in matrix(names):
        folder, out, line = files(name, make(name, *row))
        (FOLDER / folder).mkdir(parents=True, exist_ok=True)
        for k, v in out.items():
            (FOLDER / folder / k).write_text(v)
        known[folder] = line
        print(f"{folder}: {line['runtimeBytes']} bytes")
    path.write_text(json.dumps({"schema": "hence.compiled.v1", "builds": dict(sorted(known.items()))}, indent=1) + "\n")


def check(compile_again=True):
    known, bad, again, absent = json.loads((FOLDER / "manifest.json").read_text())["builds"], [], 0, set()
    for folder, line in known.items():
        for k, digest in line["sha256"].items():
            if sha((FOLDER / folder / k).read_bytes()) != digest:
                bad.append(f"{folder}/{k} is not the file of the manifest")
        if sha((FOLDER / "sources" / line["source"]).read_bytes()) != line["sourceSha256"]:
            bad.append(f"{folder}: its source has changed")
    there = {str(p.parent.relative_to(FOLDER)) for p in FOLDER.glob("*/*/build.json")}
    bad += [f"{x} is not in the manifest" for x in sorted(there - set(known))]
    for name, make, row in matrix([]) if compile_again else ():
        if not tool(make, row[0]).exists():
            absent.add(f"{'solc' if make is solidity else 'vyper'} {row[0]}")
            continue
        folder, _, line = files(name, make(name, *row))
        again += 1
        if known.get(folder) != line:
            bad.append(f"{folder}: a new build is different")
    print("\n".join(bad + [f"{len(known)} builds, {again} compiled again" + (f", not here: {sorted(absent)}" if absent else "")]))
    return bool(bad)


def fetch():
    COMPILERS.mkdir(parents=True, exist_ok=True)

    def get(name):
        with urllib.request.urlopen(urllib.request.Request(RELEASES + name, headers={"User-Agent": "python"}), timeout=120) as r:
            return r.read()

    known = None
    for version in dict.fromkeys(row[0] for row in SOLIDITY):
        if not (place := tool(solidity, version)).exists():
            known = known or json.loads(get("list.json"))
            path = known["releases"][version]
            data = get(path)
            if "0x" + sha(data) != next(b["sha256"] for b in known["builds"] if b["path"] == path):
                raise RuntimeError(f"{path} has another digest than the list of releases")
            place.write_bytes(data)
            place.chmod(0o755)
        print(place)
    for version, python in dict.fromkeys(row[:2] for row in VYPERS):
        if not (place := tool(vyper, version).parents[1]).exists():
            subprocess.run(["uv", "venv", "-q", "--python", python, place], check=True)
            subprocess.run(["uv", "pip", "install", "-q", "--python", place / "bin/python", f"vyper=={version}",
                            "setuptools<81"], check=True)  # 0.2.16 imports pkg_resources from it
        print(place)


# Builds that answer otherwise than their source says, because of their compiler.
KNOWN = {("Purse", f"vyper-0.3.7-legacy-{x}"): "CVE-2023-30629: raw_call without output gives the wrong success value, so that "
         "`take` reverts although the ether could be sent" for x in ("none", "gas")}
ALICE, BOB = "0x" + "a1" * 20, "0x" + "b0" * 20
MINTER = "0xf0887ba65ee2024ea881d91b74c2450ef19e1557f03bed3ea9f16b037cbe2dc9"     # the hash of this word
LONG = "A text of more than thirty-two bytes has slots of its own."
# Who calls, the method, its arguments, and the ether sent along. All builds of a contract get the same calls in the same
# order. None is the maker of the contract, "Self" the address of the contract.
CALLS = {
    "Roles": [(BOB, "grant(bytes32,address)", [MINTER, BOB]), (None, "grant(bytes32,address)", [MINTER, BOB]), (None, "grant(bytes32,address)", [MINTER, BOB]),
              (BOB, "mint(address,uint256)", [ALICE, 1000]), (ALICE, "mint(address,uint256)", [ALICE, 1]), (BOB, "mint(address,uint256)", [BOB, 2**256 - 1]),
              (BOB, "isMinter(address)", [BOB]), (BOB, "isMinter(address)", [ALICE]), (BOB, "has(bytes32,address)", ["0x" + "0" * 64, ALICE]),
              (None, "revoke(bytes32,address)", [MINTER, BOB]), (BOB, "mint(address,uint256)", [BOB, 1]), (BOB, "has(bytes32,address)", [MINTER, BOB]),
              (BOB, "held(address)", [ALICE]), (BOB, "supply()", [])],
    "Counter": [(ALICE, "bump(uint256)", [5]), (BOB, "bump(uint256)", [7]), (ALICE, "bump(uint256)", [0]),
                (ALICE, "bump(uint256)", [2**256 - 1]), (ALICE, "total()", []), (ALICE, "count(address)", [ALICE]),
                (ALICE, "clear()", []), (ALICE, "total()", []), (ALICE, "count(address)", [ALICE]), (BOB, "clear()", []),
                (BOB, "total()", []), (BOB, "bump(uint256)", [1], 1)],
    "Packed": [(ALICE, "open(uint128,uint32)", [100, 7]), (ALICE, "open(uint128,uint32)", [1, 1]),
               (BOB, "add(uint128)", [1]), (ALICE, "add(uint128)", [2**128 - 100]), (ALICE, "add(uint128)", [2**128 - 101]),
               (ALICE, "setRate(address,uint32)", [ALICE, 9]),
               (None, "setRate(address,uint32)", [ALICE, 9]), (None, "setRate(address,uint32)", [BOB, 9]),
               (ALICE, "positions(address)", [ALICE]), (ALICE, "opened()", []), (ALICE, "owner()", []),
               (ALICE, "close()", []), (ALICE, "close()", []), (ALICE, "positions(address)", [ALICE]), (ALICE, "opened()", [])],
    "Token": [(None, "transfer(address,uint256)", [ALICE, 1000]), (ALICE, "transfer(address,uint256)", [BOB, 1001]),
              (ALICE, "transfer(address,uint256)", [0, 1]), (ALICE, "transfer(address,uint256)", [ALICE, 400]),
              (ALICE, "approve(address,uint256)", [BOB, 300]), (BOB, "transferFrom(address,address,uint256)", [ALICE, BOB, 301]),
              (BOB, "transferFrom(address,address,uint256)", [ALICE, BOB, 200]), (BOB, "allowance(address,address)", [ALICE, BOB]),
              (BOB, "balanceOf(address)", [ALICE]), (BOB, "balanceOf(address)", [BOB]), (BOB, "totalSupply()", []),
              (BOB, "name()", []), (BOB, "symbol()", []), (BOB, "decimals()", []), (ALICE, "nothing()", [])],
    "Purse": [(ALICE, "pay()", [], 1000), (BOB, "pay()", [], 1), (ALICE, "take(uint256)", [1001]), (ALICE, "take(uint256)", [400]),
              (ALICE, "take(uint256)", [1], 1), (ALICE, "paid(address)", [ALICE]), (BOB, "paid(address)", [BOB]),
              (BOB, "take(uint256)", [1]), (BOB, "take(uint256)", [1])],
    "Owned": [(None, "charge(uint256)", [10**6]), (ALICE, "charge(uint256)", [2**255]), (ALICE, "offer(address)", [ALICE]),
              (None, "offer(address)", [ALICE]), (BOB, "accept()", []), (ALICE, "accept()", []), (ALICE, "owner()", []),
              (ALICE, "next()", []), (None, "pause()", []), (ALICE, "resume()", []), (ALICE, "pause()", []), (ALICE, "phase()", []),
              (ALICE, "charge(uint256)", [1]), (ALICE, "resume()", []), (ALICE, "close()", []), (ALICE, "pause()", []),
              (ALICE, "fee()", [])],
    "Lists": [(ALICE, "drop()", []), (ALICE, "push(uint256)", [3]), (ALICE, "extend(uint256[])", [[4, 5, 6]]), (ALICE, "size()", []),
              (ALICE, "sum()", []), (ALICE, "set(uint256,uint256)", [1, 40]), (ALICE, "set(uint256,uint256)", [4, 1]),
              (ALICE, "items(uint256)", [1]), (ALICE, "items(uint256)", [4]), (ALICE, "drop()", []), (ALICE, "sum()", []),
              (ALICE, "sumOf(uint256[])", [[]]), (ALICE, "sumOf(uint256[])", [[1, 2, 3, 4]]),
              (ALICE, "sumOf(uint256[])", [[2**256 - 1, 1]]), (ALICE, "extend(uint256[])", [[2**256 - 1]]), (ALICE, "sum()", [])],
    "Text": [(ALICE, "text()", []), (ALICE, "say(string)", ["short"]), (ALICE, "text()", []), (ALICE, "size()", []),
             (ALICE, "say(string)", [LONG]), (ALICE, "text()", []), (ALICE, "same(string)", [LONG]),
             (ALICE, "same(string)", ["short"]), (ALICE, "say(string)", ["x" * 65]), (ALICE, "say(string)", ["y" * 31]),
             (ALICE, "text()", []), (ALICE, "say(string)", ["z" * 32]), (ALICE, "text()", []), (ALICE, "say(string)", [""]),
             (ALICE, "size()", [])],
    "Echo": [(ALICE, "echo(string)", ["short"]), (ALICE, "echo(string)", [""]), (ALICE, "echo(string)", ["y" * 31]),
             (ALICE, "echo(string)", ["z" * 32]), (ALICE, "echo(string)", [LONG]), (ALICE, "echo(string)", ["x" * 64]),
             (ALICE, "echo(string)", ["x" * 65]), (ALICE, "pick(bool,string,string)", [1, "left", "y" * 33]),
             (ALICE, "pick(bool,string,string)", [0, "left", "y" * 33]), (ALICE, "pick(bool,string,string)", [0, "", ""]),
             (ALICE, "pick(bool,string,string)", [1, "x" * 65, "b"]), (ALICE, "pick(bool,string,string)", [1, "a", "x" * 65])],
    "Figures": [(ALICE, "move(int256)", [-5]), (ALICE, "total()", []), (ALICE, "move(int256)", [-(2**255)]),
                (ALICE, "move(int256)", [2**255 - 1]), (ALICE, "total()", []), (ALICE, "set(int64)", [-(2**63)]),
                (ALICE, "grow(int64)", [-1]), (ALICE, "grow(int64)", [7]), (ALICE, "small()", []), (ALICE, "half(int256)", [-7]),
                (ALICE, "half(int256)", [7]), (ALICE, "rest(int256,int256)", [-7, 3]), (ALICE, "rest(int256,int256)", [7, -3]),
                (ALICE, "rest(int256,int256)", [7, 0]), (ALICE, "down(int256,uint256)", [-8, 2]), (ALICE, "down(int256,uint256)", [9, 1]),
                (ALICE, "least(int256,int256)", [-1, 1]), (ALICE, "cube(uint256)", [5]), (ALICE, "cube(uint256)", [2**86]),
                (ALICE, "tenTo(uint256)", [77]), (ALICE, "tenTo(uint256)", [78]), (ALICE, "sumMod(uint256,uint256,uint256)", [2**256 - 1, 2, 10]),
                (ALICE, "productMod(uint256,uint256,uint256)", [2**255, 6, 7]), (ALICE, "sumMod(uint256,uint256,uint256)", [1, 1, 0])],
    "Vault": [(ALICE, "deposit(uint256)", [100]), (None, "deposit(uint256)", [0]), (None, "deposit(uint256)", [1000]),
              (None, "sharesOf(address)", [None]), (None, "gift", []), (None, "deposit(uint256)", [100]), (None, "totalShares()", []),
              (None, "redeem(uint256)", [2000]), (None, "redeem(uint256)", [500]), (None, "totalShares()", []),
              (None, "redeem(uint256)", [0]), (None, "asset()", [])],
    "Pool": [(ALICE, "price(uint256)", [0]), (ALICE, "price(uint256)", [5]), (ALICE, "buy(uint256)", [0], 7), (None, "gift", []),
             (ALICE, "price(uint256)", [0]), (ALICE, "price(uint256)", [1000]), (ALICE, "buy(uint256)", [501], 1000), (ALICE, "buy(uint256)", [0]),
             (ALICE, "buy(uint256)", [100], 1000), (None, "gift", []), (BOB, "price(uint256)", [1000]), (BOB, "buy(uint256)", [251], 1000),
             (BOB, "buy(uint256)", [250], 1000), (BOB, "price(uint256)", [2**256 - 1]), (BOB, "price(uint256)", [2**255]), (BOB, "token()", [])],
    "Grid": [(ALICE, "put(uint256,uint256,uint256)", [1, 2, 50]), (BOB, "put(uint256,uint256,uint256)", [1, 3, 7]),
             (BOB, "put(uint256,uint256,uint256)", [1, 2, 20]), (ALICE, "put(uint256,uint256,uint256)", [4, 0, 1]),
             (ALICE, "read(uint256,uint256)", [1, 2]), (ALICE, "read(uint256,uint256)", [9, 9]), (ALICE, "row(uint256)", [1]),
             (ALICE, "sums(uint256)", [1]), (ALICE, "sums(uint256)", [4]), (ALICE, "total()", []),
             (ALICE, "put(uint256,uint256,uint256)", [3, 3, 2**256 - 1]), (ALICE, "total()", [])],
    "Plain": [(ALICE, "undo()", []), (ALICE, "put(uint256)", [5]), (BOB, "put(uint256)", [7]), (ALICE, "put(uint256)", [0]),
              (ALICE, "put(uint256)", [2**256 - 1]), (ALICE, "total()", []), (ALICE, "last()", []), (BOB, "undo()", []),
              (BOB, "undo()", []), (ALICE, "total()", []), (ALICE, "last()", [])],
    "Named": [(ALICE, "name()", []), (ALICE, "motto()", []), (ALICE, "maker()", [])],
    "Late": [(None, "transferFrom(address,address,uint256)", [None, BOB, 5]), (None, "approve(address,uint256)", [BOB, 10**24]),
             (BOB, "transferFrom(address,address,uint256)", [None, BOB, 5]), (BOB, "transferFrom(address,address,uint256)", [None, None, 7]),
             (BOB, "transferFrom(address,address,uint256)", [None, BOB, 2**256 - 1]),
             (BOB, "transferFrom(address,address,uint256)", [None, BOB, 10**24 - 5]), (BOB, "allowance(address,address)", [None, BOB]),
             (BOB, "balanceOf(address)", [None]), (BOB, "balanceOf(address)", [BOB]),
             (ALICE, "transferFrom(address,address,uint256)", [BOB, BOB, 1])],
    "Tiers": [(ALICE, "join(uint256)", [15]), (ALICE, "join(uint256)", [16]), (ALICE, "last()", []), (BOB, "join(uint256)", [1000]),
              (BOB, "join(uint256)", [1001]), (BOB, "join(uint256)", [10]), (ALICE, "join(uint256)", [2**256 - 1]),
              (ALICE, "join(uint256)", [10**20]), (BOB, "members()", []), (BOB, "total()", []), (BOB, "fees()", []), (BOB, "age()", []),
              (BOB, "last()", []), (BOB, "shares(address)", [ALICE]), (BOB, "shares(address)", [BOB])]}


def encode(values):
    """The arguments of a call: numbers, addresses, texts and lists of numbers."""
    def word(x):
        return (int(x, 16) if isinstance(x, str) else x % 2**256).to_bytes(32, "big")

    head, tail = b"", b""
    for x in values:
        if isinstance(x, list) or isinstance(x, str) and not x.startswith("0x"):
            data = b"".join(map(word, x)) if isinstance(x, list) else x.encode() + bytes(-len(x) % 32)
            head, tail = head + word(32 * len(values) + len(tail)), tail + word(len(x)) + data
        else:
            head += word(x)
    return (head + tail).hex()


def run(names):
    """The same calls to all builds must end the same way."""
    port, wrong, made, known = 18561, [], 0, []
    anvil = subprocess.Popen(["anvil", "--port", str(port), "--hardfork", "cancun", "--silent", "--timestamp", "1700000000"])

    def rpc(method, *params):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        with urllib.request.urlopen(urllib.request.Request(f"http://127.0.0.1:{port}", body,
                                                           {"Content-Type": "application/json"}), timeout=30) as r:
            return json.load(r)

    def mined(answer):
        if "result" not in answer:
            raise RuntimeError(f"a transaction was refused: {answer}")
        for _ in range(100):
            if receipt := rpc("eth_getTransactionReceipt", answer["result"])["result"]:
                return receipt
            time.sleep(0.02)
        raise RuntimeError("a transaction was not mined")

    def create(place, args):
        code = (place / "creation.hex").read_text().strip() + encode(args)
        return mined(rpc("eth_sendTransaction", {"from": maker, "data": "0x" + code, "gas": hex(10**7)}))["contractAddress"]

    def alike(a, b, same):
        """Builds of one source have to agree on every byte. Another source may have other reasons for the same revert, so
        there texts are compared only with texts. solc 0.4 does not fill the last word of a text in an event with zeros."""
        if same:
            return a == b
        if "returns" in (a[2], b[2]):
            full = lambda x: [(topics, data + "0" * (-(len(data) - 2) % 64)) for topics, data in x[4:] and x[4]]
            return a[:4] == b[:4] and full(a) == full(b)
        return a[:3] == b[:3] and (a[3] == b[3] or not all(x[3].startswith("0x08c379a0") for x in (a, b)))

    try:
        for _ in range(100):
            try:
                rpc("eth_chainId")
                break
            except OSError:
                time.sleep(0.1)
        maker = rpc("eth_accounts")["result"][0]
        for who in (ALICE, BOB):
            rpc("anvil_impersonateAccount", who)
            rpc("anvil_setBalance", who, hex(10**20))
        token = create(FOLDER / "Token/solc-0.8.36-legacy-200", [10**24])
        clean = rpc("evm_snapshot")["result"]
        for name in names or CONTRACTS:
            first, reverts = {}, 0
            for place in sorted(p.parent for p in (FOLDER / name).glob("*/build.json")):
                rpc("evm_revert", clean)
                clean = rpc("evm_snapshot")["result"]
                rpc("evm_setNextBlockTimestamp", 1800000000)
                facts = json.loads((place / "build.json").read_text())
                target, results = create(place, [token if x == "Token" else x for x in CONTRACTS[name]]), []
                on_chain, code = rpc("eth_getCode", target, "latest")["result"][2:], (place / "runtime.hex").read_text().strip()
                # Immutables are not known before the creation. solc leaves zeros in their places, Vyper puts them behind the code.
                for x in (x for v in facts["runtime"].get("immutables", {}).values() for x in v):
                    a, b = 2 * x["start"], 2 * (x["start"] + x["length"])
                    on_chain = on_chain[:a] + "0" * (b - a) + on_chain[b:]
                behind = on_chain[len(code):] if facts["language"] == "Vyper" else ""
                if not on_chain == code + behind or len(behind) not in (0, 64):
                    wrong.append(f"{name}/{place.name}: the chain has another runtime than runtime.hex")
                if name == "Vault":
                    mined(rpc("eth_sendTransaction", {"from": maker, "to": token, "data": "0x095ea7b3" + encode([target, 10**6])}))
                for i, (who, method, values, *ether) in enumerate(CALLS[name]):
                    rpc("evm_setNextBlockTimestamp", 1800000012 + 12 * i)
                    to, selector = target, facts["methods"].get(method, "12345678")
                    if method == "gift":  # tokens that nobody deposited
                        to, selector, values = token, "a9059cbb", [target, 500]
                    data = "0x" + selector + encode([maker if x is None else x for x in values])
                    call = {"from": who or maker, "to": to, "data": data, "gas": hex(10**6), "value": hex(*ether or [0])}
                    said = rpc("eth_call", call, "latest")
                    if "result" in said:
                        done = mined(rpc("eth_sendTransaction", call))
                        logs = [([y.replace(target[2:], "Self") for y in x["topics"]], x["data"].replace(target[2:], "Self"))
                                for x in done["logs"]]
                        results.append((method, str(values)[:80], "returns", said["result"].replace(target[2:], "Self"), logs))
                    else:
                        results.append((method, str(values)[:80], "reverts", said["error"].get("data") or "0x"))
                made, reverts = made + len(results), sum(r[2] == "reverts" for r in results)
                source = facts["sources"]["0"]
                other = [(build, a, b) for x, (build, seen) in first.items() if x in (source, next(iter(first)))
                         for a, b in zip(seen, results) if not alike(a, b, x == source)]
                if (name, place.name) in KNOWN:
                    known.append(f"{name}/{place.name}: {KNOWN[name, place.name]}")
                    if not other:
                        wrong.append(f"{name}/{place.name}: a known difference is gone")
                    continue
                wrong += [f"{name}: {build} says {a}, {place.name} says {b}" for build, a, b in other[:1]]
                first.setdefault(source, (place.name, results))
            print(f"{name}: {len(CALLS[name])} calls, {reverts} of them revert, "
                  f"{len(list((FOLDER / name).glob('*/build.json')))} builds from {len(first)} sources", flush=True)
    finally:
        anvil.terminate()
        anvil.wait()
    print("\n".join(known + wrong + [f"{made} calls, {len(known)} builds with a known fault, {len(wrong)} surprises"]))
    return bool(wrong)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["build", "check", "run", "fetch"])
    parser.add_argument("names", nargs="*", help="contracts to build or run, otherwise all")
    args = parser.parse_args()
    if unknown := set(args.names) - set(CONTRACTS):
        parser.error(f"unknown contracts: {sorted(unknown)}")
    return {"build": build, "run": run}[args.action](args.names) if args.action in ("build", "run") else \
        {"check": check, "fetch": fetch}[args.action]()


if __name__ == "__main__":
    sys.exit(main())
