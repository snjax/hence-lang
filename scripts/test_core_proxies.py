#!/usr/bin/env python3
"""Proxies of all compilers of the matrix: does the check see that their code passes every call on, and does it refuse the others?

    python3 -B scripts/test_core_proxies.py            looks at the stored bytes
    python3 -B scripts/test_core_proxies.py --write    compiles them again first

A right proxy has to be accepted with the place where the address of the other code stands. A proxy with a fault does something else
with some call, and nothing may be found for it.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import compiled_corpus as corpus

ROOT = Path(__file__).resolve().parents[1]
STORED = ROOT / "tests/core/proxies.json"
SLOT = 0x360894A13BA1A3210667C828492DB98DCA3E2076CC3735A920A3CA505D382BBC
OTHER = "be" * 20

PASS = """calldatacopy({at}, 0, calldatasize())
            let ok := delegatecall(gas(), to, {at}, calldatasize(), 0, 0)
            returndatacopy({at}, 0, returndatasize())
            switch ok case 0 {{ revert({at}, returndatasize()) }} default {{ return({at}, returndatasize()) }}"""
# Where the address stands, and how the code gets at it.
STYLES = {
    "slot": ("bytes32 internal constant SLOT = " + hex(SLOT) + ";", "bytes32 slot = SLOT; assembly { sstore(slot, to) }",
             "bytes32 slot = SLOT; address to; assembly { to := sload(slot) }", PASS.format(at=0)),
    "state": ("address code;", "code = to;", "address to = code;", "let at := mload(0x40)\n            " + PASS.format(at="at")),
    "fixed": ("address immutable code;", "code = to;", "address to = code;", PASS.format(at=0)),
}
# Changes of the proxy "state". Each of them passes some call on in another way, or not at all.
FAULTS = {
    "the selector is cut off": ("calldatacopy(at, 0, calldatasize())", "calldatacopy(at, 4, calldatasize())"),
    "one byte less is passed on": ("to, at, calldatasize()", "to, at, sub(calldatasize(), 1)"),
    "at most four words are passed on": ("to, at, calldatasize()", "to, at, 128"),
    "the input is changed": ("let ok :=", "mstore(at, 7)\n            let ok :="),
    "a part of the gas is kept": ("delegatecall(gas()", "delegatecall(sub(gas(), 5000)"),
    "the gas is a number": ("delegatecall(gas()", "delegatecall(100000"),
    "an ordinary call": ("delegatecall(gas(), to,", "call(gas(), to, callvalue(),"),
    "a static call": ("delegatecall", "staticcall"),
    "the address depends on the call": ("let ok :=", "if calldataload(4) { to := calldataload(4) }\n            let ok :="),
    "the address is another field's": ("let ok :=", "if caller() { to := sload(1) }\n            let ok :="),
    "a write before the call": ("let ok :=", "sstore(5, caller())\n            let ok :="),
    "a write behind the call": ("switch ok", "sstore(5, ok)\n            switch ok"),
    "two calls": ("let ok :=", "pop(delegatecall(gas(), to, at, calldatasize(), 0, 0))\n            let ok :="),
    "a failure is a success": ("case 0 { revert(at,", "case 0 { return(at,"),
    "a success is a failure": ("default { return(at,", "default { revert(at,"),
    "the answer is dropped": ("return(at, returndatasize())", "return(at, 0)"),
    "the answer is moved": ("return(at,", "return(add(at, 1),"),
    "the answer is changed": ("switch ok", "mstore(at, 1)\n            switch ok"),
    "the answer goes over the call": ("calldatasize(), 0, 0)", "calldatasize(), at, 32)"),
    "some calls end before": ("let at :=", "if iszero(calldatasize()) { stop() }\n            let at :="),
    "calls with ether are refused": ("let at :=", "if callvalue() { revert(0, 0) }\n            let at :="),
    "one caller is refused": ("let at :=", "if eq(caller(), 1) { revert(0, 0) }\n            let at :="),
    "one method is its own": ("let at :=", "if eq(shr(224, calldataload(0)), 0xa619486e) { mstore(0, to) return(0, 32) }\n            let at :="),
}
# Written by hand or by Vyper. The last one always answers with 4096 bytes.
CLONES = {
    "EIP-1167": (f"363d3d373d3d3d363d73{OTHER}5af43d82803e903d91602b57fd5bf3", True),
    "EIP-1167 in the order of 0age": (f"3d3d3d3d363d3d37363d73{OTHER}5af43d3d93803e602a57fd5bf3", True),
    "EIP-1167 with PUSH0": (f"5f5f365f5f37365f73{OTHER}5af43d5f5f3e5f3d91602a57fd5bf3", True),
    "EIP-1167 without its last jump": (f"363d3d373d3d3d363d73{OTHER}5af43d82803e903df3", False),
    "clone of Vyper 0.2": (f"366000600037611000600036600073{OTHER}5af4602c57600080fd5b6110006000f3", False),
}


def source(version, style, fault=None):
    """A proxy in the words of this version of Solidity."""
    fields, first, load, body = STYLES[style]
    if fault:
        assert body.count(fault[0]) == 1, f"{fault[0]} is not in the source once"
        body = body.replace(*fault)
    if version < (0, 6):
        body = re.sub(r"\b(gas|calldatasize|returndatasize|caller|callvalue)\(\)", r"\1", body)
        entry = "function() external payable { pass(); }"
    else:
        entry = "fallback() external payable { pass(); }\n    receive() external payable { pass(); }"
    return f"""pragma solidity >=0.4.24;
contract Proxy {{
    {fields}
    constructor(address to){' public' if version < (0, 7) else ''} {{ {first} }}
    {entry}
    function pass() internal {{
        {load}
        assembly {{
            {body}
        }}
    }}
}}
"""


def compiled(row, style, fault=None):
    """The runtime code, with an address in its immutable places."""
    version, _, evm, ir, runs = row
    settings = {"evmVersion": evm, **({"viaIR": True} if ir else {}), "optimizer": {"enabled": runs is not None, "runs": runs or 200},
                "outputSelection": {"*": {"*": ["evm.deployedBytecode"]}}}
    text = source(tuple(map(int, version.split("."))), style, fault)
    said = subprocess.run([corpus.tool(corpus.solidity, version), "--standard-json"], text=True, capture_output=True, check=True,
                          input=json.dumps({"language": "Solidity", "sources": {"Proxy.sol": {"content": text}}, "settings": settings}))
    out = json.loads(said.stdout)
    if errors := [e["formattedMessage"] for e in out.get("errors", []) if e["severity"] == "error"]:
        raise RuntimeError(f"{version} {style}: {errors[0]}")
    made = out["contracts"]["Proxy.sol"]["Proxy"]["evm"]["deployedBytecode"]
    code = made["object"]
    for places in made.get("immutableReferences", {}).values():
        for at in places:
            code = code[:2 * at["start"]] + OTHER.zfill(64) + code[2 * at["start"] + 64:]
    return code


def write():
    right, wrong = {}, {}
    for row in corpus.SOLIDITY:
        version, _, _, ir, runs = row
        name = f"solc-{version}-{'ir' if ir else 'legacy'}-{'off' if runs is None else runs}"
        for style in STYLES:
            if style != "fixed" or tuple(map(int, version.split("."))) >= (0, 6, 5):
                right[f"{style} {name}"] = compiled(row, style)
        if version == "0.8.26" and runs == 200:
            wrong |= {f"{fault} {name}": compiled(row, "state", change) for fault, change in FAULTS.items()}
    for name, (code, passes) in CLONES.items():
        (right if passes else wrong)[name] = code
    STORED.write_text(json.dumps({"schema": "hence.proxies.v1", "passes": right, "refused": wrong}, indent=1) + "\n")


def site(name):
    """What the search has to find for a proxy that passes its calls on."""
    return f"slot {SLOT}" if name.startswith("slot") else "slot 0" if name.startswith("state") else f"code {int(OTHER, 16)}"


def found(codes):
    """What the check says about each code."""
    text = """import Hence.Core.Sound.Proxy
open Hence.Core.Sound
def bytes (s : String) : List UInt8 :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List UInt8 | a::b::r => UInt8.ofNat (16*digit a + digit b)::go r | _ => []
  go s.toList
def shown (s : String) : String := match Front.find (bytes s) with
  | none => "none" | some F => match F.site with | .code a => s!"code {a}" | .slot k => s!"slot {k}"
""" + "".join(f'#eval IO.println (shown "{code}")\n' for code in codes)
    subprocess.run(["lake", "build", "Hence.Core.Sound.Proxy"], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    with TemporaryDirectory(prefix="hence-proxies-") as tmp:
        path = Path(tmp) / "Proxies.lean"
        path.write_text(text)
        run = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, text=True, capture_output=True)
    lines = run.stdout.splitlines()
    if run.returncode or len(lines) != len(codes):
        sys.exit(run.stdout[-3000:] + run.stderr[-3000:])
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true")
    if parser.parse_args().write:
        write()
    stored = json.loads(STORED.read_text())
    rows = [(name, code, site(name)) for name, code in stored["passes"].items()] + [(name, code, "none") for name, code in stored["refused"].items()]
    bad = 0
    for (name, _, wanted), said in zip(rows, found([code for _, code, _ in rows])):
        if said != wanted:
            bad += 1
            print(f"WRONG {name}: {said}, not {wanted}")
    print(f"{len(stored['passes'])} proxies, {len(stored['refused'])} with a fault, {bad} wrong")
    return bad > 0 or not rows


if __name__ == "__main__":
    sys.exit(main())
