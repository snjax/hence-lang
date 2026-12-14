"""Prove and execute a Liquidity history from deployment, then check its observed receipts."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify import ALLOWED, ROOT, WORK, unique

SCRIPTS = ROOT / "scripts"
TARGET = {"pool": 256, "A": 30, "B": 40}
METHODS = {n: json.loads((ROOT / f"backend/{n}.json").read_text(), object_pairs_hook=unique)["methods"]
           for n in ("liquidity", "token")}
MODULE = "LiquidityTrace"


def uint(n, bits=256):
    if type(n) is not int or not 0 <= n < 2**bits:
        raise ValueError(f"Expected uint{bits}, got {n!r}")
    return n


def fields(d, required, optional):
    if not isinstance(d, dict) or required - d.keys() or d.keys() - required - optional:
        raise ValueError(f"Expected fields {sorted(required)} and optional {sorted(optional)}, got {d!r}")


def expected(v):
    if type(v) is int:
        return "returned", uint(v).to_bytes(32, "big")
    if v in ("empty", "revert", "exception"):
        return {"empty": "returned", "revert": "reverted", "exception": "exception"}[v], b""
    if isinstance(v, str) and re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", v):
        return "returned", bytes.fromhex(v[2:])
    raise ValueError(f"Invalid expected result {v!r}")


def encode(call):
    fields(call, {"sender", "target", "method"}, {"args", "gas", "static", "expect", "children"})
    t, name = call["target"], call["method"]
    if not isinstance(t, str) or t not in TARGET:
        raise ValueError(f"Unknown target {t!r}")
    methods = METHODS["liquidity" if t == "pool" else "token"]
    if not isinstance(name, str) or name not in methods or not re.fullmatch("[A-Za-z][A-Za-z0-9]*", name):
        raise ValueError(f"Unknown method {t}.{name}")
    sig = methods[name]["signature"]
    types = sig.split("(")[1][:-1]
    types = types.split(",") if types else []
    args = call.get("args", [])
    if not isinstance(args, list) or len(args) != len(types):
        raise ValueError(f"Expected {sig}")
    for n, ty in zip(args, types):
        uint(n, {"uint256": 256, "address": 160}[ty])
    sender, gas, static = uint(call["sender"], 160), uint(call.get("gas", 300000)), call.get("static", False)
    if type(static) is not bool:
        raise ValueError("static must be a boolean")
    children = call.get("children", [])
    if not isinstance(children, list) or any(v not in ("A", "B") for v in children):
        raise ValueError("Expected an ordered list of A and B child targets")
    if "expect" in call:
        expected(call["expect"])
    header = "header" if t == "pool" else "Token.header"
    line = f"    packet {sender} {TARGET[t]} ({header} .{name}).selector {args} {gas} {str(static).lower()}"
    data = methods[name]["selector"].to_bytes(4, "big") + b"".join(n.to_bytes(32, "big") for n in args)
    return line, data


def source(doc):
    fields(doc, {"creator", "calls"}, {"deployGas"})
    if not isinstance(doc["calls"], list):
        raise ValueError("Expected an array of calls")
    calls = ",\n".join(encode(c)[0] for c in doc["calls"])
    return ((SCRIPTS / "LiquidityTrace.lean.in").read_text()
            .replace("@CREATOR@", str(uint(doc["creator"], 160)))
            .replace("@GAS@", str(uint(doc.get("deployGas", 1000000))))
            .replace("@CALLS@", calls))


def check(calls, rows):
    if len(rows) != len(calls):
        raise ValueError("Receipt count mismatch")
    for i, (c, r) in enumerate(zip(calls, rows), 1):
        label = f"Call {i} {c['target']}.{c['method']}"
        if (r["sender"], r["target"], r["gas"], r["static"], bytes(r["input"])) != (
                c["sender"], TARGET[c["target"]], c.get("gas", 300000), c.get("static", False), encode(c)[1]):
            raise ValueError(f"{label} input mismatch")
        if "expect" in c and (r["exit"], bytes(r["data"])) != expected(c["expect"]):
            raise ValueError(f"{label} expected {c['expect']}, got {r['exit']} 0x{bytes(r['data']).hex()}")
        if "children" in c and [o["target"] for o in r["children"]] != [TARGET[k] for k in c["children"]]:
            raise ValueError(f"{label} child order mismatch")
        for frame in [r, *r["children"]]:
            for field in ("input", "data"):
                frame[field] = "0x" + bytes(frame[field]).hex()
    return rows


def prove(doc, folder):
    text = source(doc)
    subprocess.run(["lake", "build", "FormalEVM.Liquidity.HistoryWorld"], cwd=ROOT, check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), str(ROOT / ".lake/build/lib/lean")]))
    env.setdefault("LEAN_NUM_THREADS", "2")

    def run(*args):
        p = subprocess.run(args, cwd=ROOT, env=env, text=True, capture_output=True)
        if p.returncode:
            raise ValueError(p.stdout + p.stderr)
        return p.stdout

    path = folder / (MODULE + ".lean")
    path.write_text(text)
    log = run("lean", "--trust=0", f"--root={folder}", "-o", path.with_suffix(".olean"), path)
    axioms = re.findall(r"^'FormalEVM\.Liquidity\.Trace\.replay' depends on axioms: \[([^\]]*)\]$", log, re.M)
    if len(axioms) != 1 or set(axioms[0].split(", ")) - ALLOWED:
        raise ValueError("Unexpected axioms\n" + log)
    log = run("leanchecker", "-v", MODULE)
    if re.findall(r"^replaying (\S+)$", log, re.M) != [MODULE]:
        raise ValueError("Missing replay\n" + log)
    reader = folder / "Read.lean"
    reader.write_text((SCRIPTS / "ReadLiquidityTrace.lean.in").read_text())
    log = run("lean", f"--root={folder}", reader)
    lines = re.findall("^REPLAY (.*)$", log, re.M)
    if len(lines) != 1:
        raise ValueError("Missing interpreter output\n" + log)
    rows = check(doc["calls"], json.loads(lines[0], object_pairs_hook=unique))
    return text, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--output", type=Path, default=WORK / MODULE)
    args = parser.parse_args()
    try:
        doc = json.loads(args.trace.read_text(), object_pairs_hook=unique)
        WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=WORK) as tmp:
            text, rows = prove(doc, Path(tmp))
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / f"{MODULE}.lean").write_text(text)
        (args.output / "receipts.json").write_text(json.dumps(rows, indent=2) + "\n")
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        parser.error(str(err))
    print(f"Replayed {MODULE}. Checked {len(rows)} calls and {sum(len(r['children']) for r in rows)} children.")
    print(f"Wrote proof and interpreter receipts to {args.output}")


if __name__ == "__main__":
    main()
