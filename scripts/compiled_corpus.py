#!/usr/bin/env python3
"""Contracts that solc and Vyper compiled: the bytes, and what their compilers say about them.

    compiled_corpus.py build [NAME ...]    compiles the matrix and writes tests/compiled
    compiled_corpus.py check               compares every file with the manifest, and with a new build where the compiler is here
    compiled_corpus.py run                 creates every contract on a local Anvil and makes the same calls to all builds
    compiled_corpus.py fetch               installs the Vyper versions of the matrix, each into a folder of its own

tests/compiled/<contract>/<build>/ has runtime.hex, creation.hex (without arguments) and build.json. The bytes are what a
proof is about. Everything in build.json is a hint, since nobody has to believe a compiler.

solc is looked for in ~/.svm/<version>/solc-<version>, Vyper in ~/.cache/hence/compilers/vyper-<version>. HENCE_SOLC and
HENCE_VYPER name other folders."""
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
SOLC = Path(os.environ.get("HENCE_SOLC", Path.home() / ".svm"))
VYPER = Path(os.environ.get("HENCE_VYPER", Path.home() / ".cache/hence/compilers"))
EVM = "cancun"

# The contracts, with the constructor's arguments for `run`.
CONTRACTS = {"Counter": [], "Packed": [], "Token": [10**24]}
SOLIDITY = [("0.8.36", "solidity-0.8", ir, runs) for ir in (False, True) for runs in (None, 200, 10**6)]
VYPERS = [("0.4.3", "vyper-0.4", venom, level) for venom, level in
          ((False, "none"), (False, "gas"), (False, "codesize"), (True, "gas"))]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def solidity(name, version, folder, ir, runs):
    source = f"{folder}/{name}.sol"
    text = (FOLDER / "sources" / source).read_text()
    settings = {"evmVersion": EVM, "viaIR": ir, "optimizer": {"enabled": runs is not None, "runs": runs or 200},
                "outputSelection": {"*": {"*": ["abi", "metadata", "storageLayout", "evm.bytecode", "evm.deployedBytecode",
                                                "evm.methodIdentifiers"]}}}
    asked = {"language": "Solidity", "sources": {source: {"content": text}}, "settings": settings}
    said = subprocess.run([SOLC / version / f"solc-{version}", "--standard-json"], input=json.dumps(asked),
                          text=True, capture_output=True, check=True)
    out = json.loads(said.stdout)
    if errors := [e["formattedMessage"] for e in out.get("errors", []) if e["severity"] == "error"]:
        raise RuntimeError(f"{source}: {errors[0]}")
    c = out["contracts"][source][name]
    code, made = c["evm"]["deployedBytecode"], c["evm"]["bytecode"]
    part = lambda x: {"sourceMap": x["sourceMap"], "functions": x.get("functionDebugData", {}),
                      "linkReferences": x["linkReferences"],
                      # What a source index of the map means that is not in `sources`.
                      "generated": [{"id": g["id"], "name": g["name"]} for g in x.get("generatedSources", [])]}
    settings = {k: v for k, v in settings.items() if k != "outputSelection"}
    return f"solc-{version}-{'ir' if ir else 'legacy'}-{'off' if runs is None else runs}", code["object"], made["object"], {
        "language": "Solidity", "compiler": {"name": "solc", "version": json.loads(c["metadata"])["compiler"]["version"]},
        "settings": settings, "sources": {"0": source}, "abi": c["abi"],
        "methods": c["evm"]["methodIdentifiers"], "storageLayout": c["storageLayout"],
        "runtime": {**part(code), "immutables": code.get("immutableReferences", {})}, "creation": part(made)}


def vyper(name, version, folder, venom, level):
    source = f"{folder}/{name}.vy"
    command = [VYPER / f"vyper-{version}/bin/vyper", "--evm-version", EVM, "-O", level,
               *(["--experimental-codegen"] if venom else []), "-f", "combined_json", source]
    said = subprocess.run(command, cwd=FOLDER / "sources", text=True, capture_output=True)
    if said.returncode:
        raise RuntimeError(f"{source}: {said.stderr.strip()[-600:]}")
    out = json.loads(said.stdout)
    c = next(v for k, v in out.items() if k != "version")
    maps = ("pc_pos_map", "pc_jump_map", "error_map")
    return f"vyper-{version}-{'venom' if venom else 'legacy'}-{level}", c["bytecode_runtime"][2:], c["bytecode"][2:], {
        "language": "Vyper", "compiler": {"name": "vyper", "version": out["version"]},
        "settings": {"evmVersion": EVM, "optimize": level, "experimentalCodegen": venom}, "sources": {"0": source},
        # A selector is printed as a number there, without its leading zeros.
        "abi": c["abi"], "methods": {k: v[2:].zfill(8) for k, v in c["method_identifiers"].items()},
        "storageLayout": c["layout"], "runtime": {k: c["source_map_runtime"].get(k) for k in maps},
        "creation": {k: c["source_map"].get(k) for k in maps}}


def trailer(code):
    """The length of the CBOR data that solc puts behind the code, with its two bytes of length. 0 if there is none."""
    n = int.from_bytes(code[-2:], "big") + 2
    return n if n < len(code) and code[-n] >> 4 == 0xA and re.search(rb"solc|bzzr|ipfs", code[-n:]) else 0


def opcodes(code):
    """The opcodes from the first byte on, one after the other. Data between the code can add wrong ones."""
    seen, i = set(), 0
    while i < len(code):
        seen.add(code[i])
        i += 1 + (code[i] - 0x5F if 0x60 <= code[i] <= 0x7F else 0)
    return "".join(f"{x:02x}" for x in sorted(seen))


def matrix(names):
    for name in names or CONTRACTS:
        for make, rows in ((solidity, SOLIDITY), (vyper, VYPERS)):
            for row in rows:
                yield name, make, row


def files(name, made):
    """The folder of a build, its three files, and its line in the manifest."""
    build, runtime, creation, facts = made
    code = bytes.fromhex(runtime)
    source = (FOLDER / "sources" / facts["sources"]["0"]).read_bytes()
    out = {"runtime.hex": runtime + "\n", "creation.hex": creation + "\n",
           "build.json": json.dumps({"contract": name, "build": build, **facts}, indent=1) + "\n"}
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


def check():
    known, bad, again, absent = json.loads((FOLDER / "manifest.json").read_text())["builds"], [], 0, set()
    for folder, line in known.items():
        for k, digest in line["sha256"].items():
            if sha((FOLDER / folder / k).read_bytes()) != digest:
                bad.append(f"{folder}/{k} is not the file of the manifest")
        if sha((FOLDER / "sources" / line["source"]).read_bytes()) != line["sourceSha256"]:
            bad.append(f"{folder}: its source has changed")
    there = {str(p.parent.relative_to(FOLDER)) for p in FOLDER.glob("*/*/build.json")}
    bad += [f"{x} is not in the manifest" for x in sorted(there - set(known))]
    for name, make, row in matrix([]):
        tool = SOLC / row[0] / f"solc-{row[0]}" if make is solidity else VYPER / f"vyper-{row[0]}/bin/vyper"
        if not tool.exists():
            absent.add(tool.name if make is solidity else f"vyper-{row[0]}")
            continue
        folder, _, line = files(name, make(name, *row))
        again += 1
        if known.get(folder) != line:
            bad.append(f"{folder}: a new build is different")
    print("\n".join(bad + [f"{len(known)} builds, {again} compiled again" + (f", not here: {sorted(absent)}" if absent else "")]))
    return bool(bad)


def fetch():
    for version in sorted({row[0] for row in VYPERS}):
        place = VYPER / f"vyper-{version}"
        if not place.exists():
            subprocess.run(["uv", "venv", "-q", "--python", "3.12", place], check=True)
            subprocess.run(["uv", "pip", "install", "-q", "--python", place / "bin/python", f"vyper=={version}"], check=True)
        print(place)


ALICE, BOB = "0x" + "a1" * 20, "0x" + "b0" * 20
# Who calls, the method, its arguments. All builds of a contract get the same calls in the same order.
CALLS = {
    "Counter": [(ALICE, "bump(uint256)", [5]), (BOB, "bump(uint256)", [7]), (ALICE, "bump(uint256)", [0]),
                (ALICE, "bump(uint256)", [2**256 - 1]), (ALICE, "total()", []), (ALICE, "count(address)", [ALICE]),
                (ALICE, "clear()", []), (ALICE, "total()", []), (ALICE, "count(address)", [ALICE]), (BOB, "clear()", []),
                (BOB, "total()", [])],
    "Packed": [(ALICE, "open(uint128,uint32)", [100, 7]), (ALICE, "open(uint128,uint32)", [1, 1]),
               (BOB, "add(uint128)", [1]), (ALICE, "add(uint128)", [2**128 - 100]), (ALICE, "add(uint128)", [2**128 - 101]),
               (ALICE, "add(uint128)", [2**128]), (ALICE, "setRate(address,uint32)", [ALICE, 9]),
               (None, "setRate(address,uint32)", [ALICE, 9]), (None, "setRate(address,uint32)", [BOB, 9]),
               (ALICE, "positions(address)", [ALICE]), (ALICE, "opened()", []), (ALICE, "owner()", []),
               (ALICE, "close()", []), (ALICE, "close()", []), (ALICE, "positions(address)", [ALICE]), (ALICE, "opened()", [])],
    "Token": [(None, "transfer(address,uint256)", [ALICE, 1000]), (ALICE, "transfer(address,uint256)", [BOB, 1001]),
              (ALICE, "transfer(address,uint256)", [0, 1]), (ALICE, "transfer(address,uint256)", [ALICE, 400]),
              (ALICE, "approve(address,uint256)", [BOB, 300]), (BOB, "transferFrom(address,address,uint256)", [ALICE, BOB, 301]),
              (BOB, "transferFrom(address,address,uint256)", [ALICE, BOB, 200]), (BOB, "allowance(address,address)", [ALICE, BOB]),
              (BOB, "balanceOf(address)", [ALICE]), (BOB, "balanceOf(address)", [BOB]), (BOB, "totalSupply()", []),
              (BOB, "name()", []), (BOB, "symbol()", []), (BOB, "decimals()", []),
              (ALICE, "balanceOf(address)", [2**160]), (ALICE, "nothing()", [])]}


def run():
    """The same calls to all builds must end the same way. Reverts without a text of the source may differ in their data."""
    port, wrong = 18561, []
    anvil = subprocess.Popen(["anvil", "--port", str(port), "--hardfork", EVM, "--silent", "--timestamp", "1700000000"])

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

    def word(x):
        return f"{int(x, 16) if isinstance(x, str) else x:064x}"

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
        clean = rpc("evm_snapshot")["result"]
        for name, args in CONTRACTS.items():
            first = None
            for place in sorted((FOLDER / name).glob("*/build.json")):
                rpc("evm_revert", clean)
                clean = rpc("evm_snapshot")["result"]
                rpc("evm_setNextBlockTimestamp", 1800000000)
                facts = json.loads(place.read_text())
                code = (place.parent / "creation.hex").read_text().strip() + "".join(map(word, args))
                receipt = mined(rpc("eth_sendTransaction", {"from": maker, "data": "0x" + code, "gas": hex(10**7)}))
                target, results = receipt["contractAddress"], []
                if rpc("eth_getCode", target, "latest")["result"][2:] != (place.parent / "runtime.hex").read_text().strip():
                    wrong.append(f"{place.parent.name}: the chain has another runtime than runtime.hex")
                for who, method, values in CALLS[name]:
                    selector = facts["methods"].get(method, "12345678")
                    call = {"from": who or maker, "to": target, "data": "0x" + selector + "".join(map(word, values)), "gas": hex(10**6)}
                    said = rpc("eth_call", call, "latest")
                    if "result" in said:
                        done = mined(rpc("eth_sendTransaction", call))
                        logs = [(x["topics"], x["data"]) for x in done["logs"]]
                        results.append((method, values, "returns", said["result"], logs))
                    else:
                        data = said["error"].get("data") or "0x"
                        # Error(string) comes from the source, Panic(uint256) or nothing from the compiler.
                        results.append((method, values, "reverts", data if data.startswith("0x08c379a0") else ""))
                    rpc("evm_setNextBlockTimestamp", 1800000000 + 12 * (len(results) + 1))
                if first is None:
                    first = (place.parent.name, results)
                for a, b in zip(first[1], results):
                    if a != b:
                        wrong.append(f"{name}: {first[0]} says {a}, {place.parent.name} says {b}")
            print(f"{name}: {len(first[1])} calls, {sum(r[2] == 'reverts' for r in first[1])} of them revert, to "
                  f"{len(list((FOLDER / name).glob('*/build.json')))} builds")
    finally:
        anvil.terminate()
        anvil.wait()
    print("\n".join(wrong) or "all builds of a contract answer alike")
    return bool(wrong)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=["build", "check", "run", "fetch"])
    parser.add_argument("names", nargs="*", help="contracts to build, otherwise all")
    args = parser.parse_args()
    if unknown := set(args.names) - set(CONTRACTS):
        parser.error(f"unknown contracts: {sorted(unknown)}")
    return build(args.names) if args.action == "build" else {"check": check, "run": run, "fetch": fetch}[args.action]()


if __name__ == "__main__":
    sys.exit(main())
