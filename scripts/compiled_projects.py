#!/usr/bin/env python3
"""Contracts of real projects: the bytes that stand on the chain, with what their compiler said about them.

    compiled_projects.py fetch [NAME ...]       gets them into ~/.cache/hence/projects (HENCE_PROJECTS names another folder)
    compiled_projects.py fetch --again [NAME ...]   the same, also for those that are there already
    compiled_projects.py list                   what is there, with compiler, size and licence
    compiled_projects.py add NAME ADDRESS       gets one more contract of Ethereum and writes it into the list

tests/compiled/projects.json has for each one the address, the licence that its source names, and the digest of its runtime.
The repository has neither the sources nor the bytes, since most of them are under other licences than Hence. They come from
sourcify.dev, which compiled the sources again and found the same code. A folder has the form of tests/compiled:
runtime.hex, creation.hex, build.json, and the sources. creation.hex is the code alone. `arguments` in build.json is what
the creation on the chain had behind it, in hexadecimal digits: the arguments of the constructor. All of it is data of strangers: nothing in it is run."""
import argparse
import hashlib
import json
import os
import re
import sys
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIST = ROOT / "tests/compiled/projects.json"
PLACE = Path(os.environ.get("HENCE_PROJECTS", Path.home() / ".cache/hence/projects"))
SERVICE = "https://sourcify.dev/server/v2/contract/1/"


def answer(address):
    asked = urllib.request.Request(f"{SERVICE}{address}?fields=all", headers={"User-Agent": "python"})
    with urllib.request.urlopen(asked, timeout=120) as r:
        return json.load(r)


def licence(texts):
    """What the sources say. Old ones have only the head of the licence in a comment."""
    named = sorted({x for t in texts for x in re.findall(r"SPDX-License-Identifier:\s*([\w.+-]+)", t)})
    if named:
        return ", ".join(named)
    whole = " ".join(texts)
    heads = {"GPL-3.0": "GNU GENERAL PUBLIC LICENSE", "AGPL-3.0": "GNU Affero General Public License", "GPL": "GNU General Public License",
             "MIT": "@license MIT"}
    return next((k for k, v in heads.items() if v in whole), "not named")


def stored(name, said):
    """Writes the folder of a contract and returns its line for the list."""
    c, code, made = said["compilation"], said["runtimeBytecode"], said["creationBytecode"] or {}
    runtime, creation = (x.removeprefix("0x") for x in (code["onchainBytecode"], made.get("onchainBytecode") or ""))
    # The transaction of the creation carries the arguments of the constructor behind the code.
    arguments = ((made.get("transformationValues") or {}).get("constructorArguments") or "0x").removeprefix("0x")
    if not creation.endswith(arguments):
        raise RuntimeError(f"{name}: the arguments do not stand behind the creation code")
    creation = creation[:len(creation) - len(arguments)]
    out = said.get("stdJsonOutput") or {}
    path, contract = c["fullyQualifiedName"].rsplit(":", 1)
    of = (out.get("contracts") or {}).get(path, {}).get(contract, {}).get("evm", {})
    order = sorted((out.get("sources") or {}).items(), key=lambda x: x[1]["id"])
    old = said["runtimeMatch"], said["creationMatch"]
    folder = PLACE / name
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "runtime.hex").write_text(runtime + "\n")
    if creation:
        (folder / "creation.hex").write_text(creation + "\n")
    part = lambda x: {"sourceMap": x.get("sourceMap") or "", "linkReferences": x.get("linkReferences") or {},
                      "immutables": x.get("immutableReferences") or {}}
    methods = of.get("methodIdentifiers") or {x["signature"]: x["signatureHash32"][2:10]
                                              for x in (said.get("signatures") or {}).get("function", [])}
    if not methods or not all(re.fullmatch("[0-9a-f]{8}", x) for x in methods.values()):
        raise RuntimeError(f"{name}: no selectors, or something else in their place")
    if missing := [k for k, x in methods.items() if x.lstrip("0") not in runtime]:
        raise RuntimeError(f"{name}: the code does not have the selectors of {missing}")
    (folder / "build.json").write_text(json.dumps({
        "contract": name, "build": f"{c['compiler']}-{c['compilerVersion']}", "language": c["language"],
        "compiler": {"name": c["compiler"], "version": c["compilerVersion"]}, "settings": c["compilerSettings"],
        "sources": {str(v["id"]): k for k, v in order} or {"0": path}, "abi": said["abi"], "methods": methods,
        **({"arguments": arguments} if creation else {}), "storageLayout": said.get("storageLayout"), "runtime": part(code), "creation": part(made),
        "origin": {"chain": 1, "address": said["address"], "match": old}}, separators=(",", ":")) + "\n")
    for i, (path, text) in enumerate(sorted(said["sources"].items())):
        # The path comes from strangers. Only its last part is used, behind a number.
        (folder / "sources").mkdir(exist_ok=True)
        (folder / "sources" / f"{i:03}-{re.sub(r'[^A-Za-z0-9._-]', '_', path.rsplit('/', 1)[-1])[-80:]}").write_text(text["content"])
    return {"address": said["address"], "contract": contract, "compiler": f"{c['compiler']} {c['compilerVersion']}",
            "licence": licence([x["content"] for x in said["sources"].values()]), "runtimeBytes": len(runtime) // 2,
            "runtimeSha256": hashlib.sha256(bytes.fromhex(runtime)).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("action", choices=("fetch", "list", "add"))
    parser.add_argument("names", nargs="*")
    parser.add_argument("--again", action="store_true")
    a = parser.parse_args()
    known = json.loads(LIST.read_text())["contracts"] if LIST.exists() else {}
    if a.action == "add":
        name, address = a.names
        if not re.fullmatch(r"\w+", name) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", address):
            parser.error("a name of letters and digits, and an address")
        known[name] = stored(name, answer(address))
        LIST.write_text(json.dumps({"schema": "hence.projects.v1", "contracts": dict(sorted(known.items()))}, indent=1) + "\n")
        print(name, json.dumps(known[name]))
        return 0
    if unknown := set(a.names) - set(known):
        parser.error(f"unknown: {sorted(unknown)}")
    bad = 0
    for name in a.names or known:
        line, there = known[name], PLACE / name / "runtime.hex"
        if a.action == "fetch" and (a.again or not there.exists()):
            stored(name, answer(line["address"]))
            time.sleep(1)
        fits = there.exists() and hashlib.sha256(bytes.fromhex(there.read_text())).hexdigest() == line["runtimeSha256"]
        bad += there.exists() and not fits
        print(f"{name}: {line['contract']}, {line['compiler']}, {line['runtimeBytes']} bytes, {line['licence']}, "
              f"{'here' if fits else 'WRONG DIGEST' if there.exists() else 'not here'}")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
