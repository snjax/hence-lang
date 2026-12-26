"""Describe a contract that already exists: its bytes stay as they are, and a specification is written for them.

  hence import INPUT WORK      read what the bytes do, write a draft of the specification, and compare both
  hence import WORK            compare again, after a change of WORK/NAME.hence or WORK/link.json

INPUT is one of these:
  the hash of the transaction that created the contract, with --rpc for a node and --abi for the ABI
  a folder with runtime.hex (what eth_getCode answers), creation.hex (the input of that transaction) and abi.json
  a .sol or .vy file, with --compiler for the program that compiles it
  the JSON output of solc or Vyper, or an artifact of Foundry

WORK gets these files, lift.json (what the bytes do), NAME.hence (the draft), link.json (which stored table each field is),
loops.json (what was found about loops) and report.json. A method with a line `// TODO` is not described yet. NAME.hence and link.json are yours: no later run
changes them. The comparison runs both sides on Anvil. It finds mistakes and proves nothing: that does `hence verify`.
The exit code is 0 if no difference is left and every method is described, 1 if something is left, 2 for a wrong input."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from backend.lift import draft, ends, families, files, found, meet, walk
from backend.lift.declared import constants, declared, sources, vyper  # noqa: E402
import core_prove


class Unclear(Exception):
    """The input does not say enough."""


class Patient(walk.Walk):
    """A method that takes too long stays open, and the others still get their draft."""
    SECONDS = 10

    def run(self, *what, **how):
        try:
            with core_prove.within(self.SECONDS):
                return super().run(*what, **how)
        except core_prove.Late as e:
            raise walk.Lost(0, f"its paths take longer than {self.SECONDS} s") from e


class Short:
    """The trees as the draft shows them. A step that takes too long is left out, which makes the draft longer. The draft is
    written more than once, and this is done only once."""
    def __init__(self):
        self.done = {}

    def __call__(self, tree):
        if id(tree) not in self.done:
            out = tree
            try:
                for step in (meet.once, ends.straight, meet.shorter):
                    with core_prove.within(Patient.SECONDS):
                        out = step(out)
            except core_prove.Late:
                pass
            self.done[id(tree)] = out, tree
        return self.done[id(tree)][0]


def compiled(source, a):
    """What the compiler says about one file, as its standard JSON."""
    if source.suffix == ".vy":
        settings = {"outputSelection": {"*": ["abi", "evm.bytecode.object", "evm.deployedBytecode.object", "evm.methodIdentifiers", "layout"]}}
    else:
        settings = {"outputSelection": {"*": {"*": ["abi", "metadata", "storageLayout", "evm.bytecode", "evm.deployedBytecode", "evm.methodIdentifiers"]}},
                    "optimizer": {"enabled": a.runs is not None, "runs": a.runs or 200}, **({"viaIR": True} if a.via_ir else {})}
    if a.evm:
        settings["evmVersion"] = a.evm
    asked = {"language": "Vyper" if source.suffix == ".vy" else "Solidity", "sources": {source.name: {"content": source.read_text()}}, "settings": settings}
    run = subprocess.run([a.compiler, "--standard-json"], input=json.dumps(asked), capture_output=True, text=True)
    try:
        out = json.loads(run.stdout)
    except ValueError:
        raise Unclear((run.stderr or run.stdout).strip()[:500] or f"{a.compiler} gave no answer") from None
    wrong = [e.get("formattedMessage", e["message"]) for e in out.get("errors", []) if e["severity"] == "error"]
    if wrong:
        raise Unclear(wrong[0].strip())
    return out


def others(data):
    """What all contracts and interfaces of a compilation declare, in the form of `declared`: a record is written as "(uint256,address)"."""
    def spelled(x):
        inner = "("+",".join(spelled(y)["type"] for y in x.get("components", []))+")"
        return {k: v for k, v in x.items() if k != "components"} | {"type": x["type"].replace("tuple", inner, 1) if "components" in x else x["type"]}
    seen = {}
    for e in (e for cs in data.get("contracts", {}).values() for c in cs.values() for e in c.get("abi") or () if e["type"] in ("function", "event", "error")):
        e = e | {k: [spelled(x) for x in e[k]] for k in ("inputs", "outputs") if k in e}
        seen.setdefault((e["type"], e["name"], tuple(x["type"] for x in e["inputs"])), e)
    return list(seen.values())


def collect(data, name):
    """The two codes and build.json, in the format of tests/compiled."""
    if "contracts" in data:
        found = {(file, n): c for file, cs in data["contracts"].items() for n, c in cs.items() if code(c["evm"]["bytecode"]) and name in (None, n)}
        if len(found) != 1:
            raise Unclear("name one of the contracts with --name: "+", ".join(sorted({n for _, n in found})) if found else "there is no such contract with bytes")
        [((source, name), c)] = found.items()
        evm = c["evm"]
    elif "abi" in data and "bytecode" in data:
        c = data
        meta = c.get("metadata") if isinstance(c.get("metadata"), dict) else json.loads(c.get("metadata") or c.get("rawMetadata") or "{}")
        [(source, own)] = meta.get("settings", {}).get("compilationTarget", {"": name}).items()
        name = name or own
        if not name:
            raise Unclear("say the name of the contract with --name")
        evm = {"bytecode": c["bytecode"], "deployedBytecode": c["deployedBytecode"], "methodIdentifiers": c.get("methodIdentifiers", {})}
    else:
        raise Unclear("this is neither the output of a compiler nor an artifact of Foundry")
    meta = c.get("metadata") or {}
    meta = json.loads(meta) if isinstance(meta, str) and meta.startswith("{") else meta if isinstance(meta, dict) else {}
    vyper = "layout" in c or source.endswith(".vy")
    made, deployed = ({"object": x} if isinstance(x, str) else x for x in (evm["bytecode"], evm["deployedBytecode"]))
    part = lambda x: {"sourceMap": x.get("sourceMap"), "functions": x.get("functionDebugData", {}), "linkReferences": x.get("linkReferences", {})}
    settings = {k: v for k, v in meta.get("settings", {}).items() if k in ("evmVersion", "viaIR", "optimizer")}
    build = {"contract": name, "build": "", "language": "Vyper" if vyper else "Solidity",
             "compiler": {"name": "vyper" if vyper else "solc", "version": meta.get("compiler", {}).get("version") or data.get("compiler", "")},
             "settings": settings, "sources": {"0": source}, "abi": c["abi"], "declared": others(data),
             "methods": {k: v.removeprefix("0x").zfill(8) for k, v in evm["methodIdentifiers"].items()},
             "storageLayout": c.get("storageLayout") or c.get("layout"),
             "runtime": {**part(deployed), "immutables": deployed.get("immutableReferences", {})}, "creation": part(made)}
    return code(deployed), code(made), build


def code(x):
    x = x if isinstance(x, str) else x.get("object", "")
    if "__" in x:
        raise Unclear("the bytes have a gap for a library that is not linked")
    return x.removeprefix("0x")


def unfilled(code, creation, build):
    """The code as the compiler has made it. On a chain it has the values of `immutable`, where the creation code has zeros."""
    plain = bytearray(code)
    for x in families.fixed(build).values():
        for at, n in x["places"]:
            plain[at:at+n] = bytes(n)
    return bytes(plain) if code not in creation and plain in creation else code


def given(a):
    """The two codes and what the input says about them."""
    clean = lambda x: "".join(x.split()).removeprefix("0x")
    if re.fullmatch("0x[0-9a-fA-F]{64}", str(a.input)):
        if not (a.rpc and a.abi):
            raise Unclear("a transaction also needs --rpc for the address of a node and --abi for a file with the ABI")
        runtime, creation, origin = found.fetched(a.rpc, str(a.input))
        texts, build = {"runtime.hex": runtime, "creation.hex": creation}, {"origin": origin}
    elif re.fullmatch("0x[0-9a-fA-F]{40}", str(a.input)) and not a.input.exists():
        raise Unclear("this is an address. Give the transaction that created the contract, explorers show it beside the address")
    elif a.input.is_dir():
        build = json.loads(p.read_text()) if (p := a.input/"build.json").exists() else {}
        texts = {n: p.read_text() for n in ("runtime.hex", "creation.hex") if (p := a.input/n).exists()}
        if "runtime.hex" not in texts:
            raise Unclear(f"{a.input} has no runtime.hex. This file has the code of the contract, as eth_getCode answers it")
        written = sources(a.input, build)
        build.setdefault("declared", declared(written))
        build.setdefault("constants", sorted(constants(written)))
    else:
        if a.input.suffix in (".sol", ".vy") and not a.compiler:
            raise Unclear("say with --compiler which program compiles this file")
        runtime, creation, build = collect(compiled(a.input, a) if a.compiler else json.loads(a.input.read_text()), a.name)
        if a.input.suffix in (".sol", ".vy"):
            build["constants"] = sorted(constants([a.input]))
        if a.input.suffix == ".vy":
            build["declared"] += vyper([a.input.read_text()])
        texts = {"runtime.hex": runtime, "creation.hex": creation}
    file = a.abi or a.input/"abi.json"
    if a.abi or "abi" not in build:
        if not file.exists():
            raise Unclear(f"no ABI: give it with --abi, or as {a.input}/abi.json")
        build["abi"] = found.abi(file.read_text())
        build.pop("methods", None)
    build.setdefault("contract", a.name or re.sub(r"\W", "", a.work.name).lstrip("0123456789_").capitalize() or "Contract")
    build.setdefault("methods", found.methods(build["abi"]))
    build.setdefault("declared", [])
    texts = {n: clean(x) for n, x in texts.items()}
    # A selector stands in every dispatcher, in an instruction or in a table, but perhaps without its zeros in front.
    code = bytes.fromhex(texts["runtime.hex"])
    if absent := [n for n, x in build["methods"].items() if bytes.fromhex(x).lstrip(b"\0") not in code]:
        build["absent"] = absent
        if len(absent) == len(build["methods"]):
            raise Unclear("the code has none of the methods of this ABI. Is it the ABI of another contract, or of the code behind a proxy?")
    return texts, build


def start(a):
    """Fill the new folder. Gives the name of the contract."""
    import core_compare
    work = a.work
    if work.exists() and any(work.iterdir()):
        raise Unclear(f"{work} is not empty. Without INPUT, `import {work}` compares what is there")
    texts, build = given(a)
    if "creation.hex" in texts:
        code, creation = (bytes.fromhex(texts[n]) for n in ("runtime.hex", "creation.hex"))
        plain, end = unfilled(code, creation, build), 0
        if "runtime" not in build:
            if not (x := found.compiled(code, creation)):
                raise Unclear("the creation code does not contain the code of the contract. Both have to be from one contract, and creation.hex is "
                              "the input of the transaction that created it")
            plain, at, holes, words = x
            end, build["runtime"] = at+len(plain), {"immutables": holes}
            if words:
                build["storageLayout"] = {"code_layout": {f"fixed_{i+1}": {"type": "uint256", "offset": 32*i, "length": 32} for i in range(words)}}
        creation, arguments = core_compare.split(build, creation, end)
        if a.this_creation:
            entry = next((e for e in build["abi"] if e["type"] == "constructor"), {"inputs": []})
            arguments = core_compare.encode(entry["inputs"], json.loads(a.args)) if a.args else arguments
            if not arguments:
                raise Unclear("--this-creation needs the arguments of the constructor: behind creation.hex, as `arguments` in build.json, or with --args")
            # From here on they are a part of the code, so this is a constructor without arguments.
            a.args, entry["inputs"], texts["creation.hex"] = None, [], (creation+arguments).hex()
            build.pop("arguments", None)
        elif arguments:
            build["arguments"], texts["creation.hex"] = arguments.hex(), creation.hex()
        if plain != code:
            texts |= {"chain.hex": texts["runtime.hex"], "runtime.hex": plain.hex()}
    broken, first, stopped = (RecursionError, LookupError, TypeError, AttributeError, ValueError, ArithmeticError), None, None
    if "creation.hex" in texts:
        try:
            first = files.constructor(bytes.fromhex(texts["creation.hex"]), build, Patient)
        except (walk.Lost, *broken) as e:
            stopped = e
    short = Short()
    lifted, trees, tables, way = files.lift(bytes.fromhex(texts["runtime.hex"]), build, Patient, first)

    def lost(method, e):
        lifted["problems"].append({"method": method, "pc": getattr(e, "pc", 0), "why": getattr(e, "why", f"no draft: {type(e).__name__}")})
    if stopped:
        lost("constructor", stopped)
    elif first:
        try:
            draft.draft(build, {}, tables, way, first, lifted, short)
        except broken as e:
            first = lost("constructor", e)
    try:
        text = draft.draft(build, trees, tables, way, first, lifted, short)
    except broken:      # One method that has no draft leaves the others theirs.
        good = {}
        for signature, tree in trees.items():
            try:
                draft.draft(build, {signature: tree}, tables, way, None, lifted, short)
                good[signature] = tree
            except broken as e:
                lost(signature, e)
        text = draft.draft(build, good, tables, way, first, lifted, short)
    work.mkdir(parents=True, exist_ok=True)
    for n, x in {**{n: x+"\n" for n, x in texts.items()}, "build.json": json.dumps(build, indent=1)+"\n", "lift.json": json.dumps(lifted, indent=1)+"\n",
                 "link.json": "{}\n", f"{build['contract']}.hence": text}.items():
        (work/n).write_text(x)


def main(argv, prog="hence"):
    import core_compare
    ap = argparse.ArgumentParser(prog=f"{prog} import", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("input", type=Path, metavar="INPUT")
    ap.add_argument("work", type=Path, nargs="?", metavar="WORK")
    ap.add_argument("--name", help="the contract, if there are several")
    ap.add_argument("--abi", type=Path, metavar="FILE", help="the ABI, as a list, an artifact or the answer of an explorer")
    ap.add_argument("--rpc", metavar="URL", help="a node of the chain, if INPUT is a transaction. Nothing else is ever fetched")
    ap.add_argument("--compiler", metavar="PROGRAM", help="solc or vyper, for a source file")
    ap.add_argument("--runs", type=int, help="turn the optimiser of solc on, for this many runs")
    ap.add_argument("--via-ir", action="store_true")
    ap.add_argument("--evm", metavar="VERSION", help="the EVM version for the compiler")
    ap.add_argument("--this-creation", action="store_true", help="count the arguments of the constructor as a part of its code. "
                    "The specification is then about this one creation, and what these arguments fix are constants")
    core_compare.options(ap)
    a = ap.parse_args(argv)
    try:
        if a.work:
            start(a)
            a.fresh = True
        work = a.work or a.input
        if not (work/"creation.hex").exists():
            raise Unclear(f"the comparison and the proof also need {work}/creation.hex, the input of the transaction that created the contract"
                          +(f". The draft stands in {work}" if a.work else ""))
        return core_compare.run(a.work or a.input, a)
    except (Unclear, OSError, ValueError) as e:
        print(f"{prog} import: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
