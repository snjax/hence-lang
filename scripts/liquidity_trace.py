"""Prove and execute a Liquidity history from deployment, then check its observed receipts."""
import argparse
import hashlib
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
RECEIPTS = "LiquidityReceipts"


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


def wire(data):
    if len(data) == 32:
        return f"(EVM.write 32 {int.from_bytes(data, 'big')})"
    return str(list(data))


def lean_exit(status, data):
    if status in ("returned", "reverted"):
        return f".{status} {wire(data)}"
    if status in ("exception", "refused") and not data:
        return f".{status}"
    raise ValueError(f"Invalid exit {status!r}")


def observed(frame):
    status = lean_exit(frame["exit"], bytes.fromhex(frame["data"][2:]))
    return f"{status}, {uint(frame['gasLeft'])}"


def child(frame):
    owner, sender = (uint(frame[k], 160) for k in ("target", "sender"))
    static = frame["static"]
    if type(static) is not bool:
        raise ValueError("Invalid static flag")
    data = wire(bytes.fromhex(frame["input"][2:]))
    # The pool only issues zero-value calls to the code at the recipient.
    return (f"(⟨{owner}, {owner}, {sender}, 0, {data}, {uint(frame['gas'])}, {str(static).lower()}⟩, "
            f"{observed(frame)})")


def cache_source():
    """Factor opcode fetch out of EVM.step. The generated decoded_is must still close by rfl."""
    machine = (ROOT / "FormalEVM/EVM/Machine.lean").read_text()
    start = "def step (code : Bytes) (i : Input) (f : Frame) : Action :=\n"
    body = machine.split(start, 1)[-1].split("\n\n", 1)[0].rstrip()
    if start not in machine or not body.endswith("else .unsupported"):
        raise ValueError("Update cache_source for the new EVM.step definition")
    body = (body.replace("  let op := (code[f.pc]?.getD 0).toNat\n", "")
            .replace("read (width op) (code.drop (f.pc+1))", "immediate")
            .replace("jumpdests code", "dests"))
    return (SCRIPTS / "LiquidityCache.lean.in").read_text().replace("@STEP@", body).rstrip()


def receipts_source(doc, rows):
    def report(r):
        children = ", ".join(map(child, r["children"]))
        return f"    ⟨{observed(r)}, {uint(r['logs'])}, [{children}]⟩"

    def request(c):
        result = f"some ({lean_exit(*expected(c['expect']))})" if "expect" in c else "none"
        targets = f"some {[TARGET[t] for t in c['children']]}" if "children" in c else "none"
        return f"    ({result}, {targets})"

    return ((SCRIPTS / "LiquidityReceipts.lean.in").read_text()
            .replace("@CACHE@", cache_source())
            .replace("@ROWS@", ",\n".join(map(report, rows)))
            .replace("@REQUESTED@", ",\n".join(map(request, doc["calls"]))))


def prove(doc, folder, *, receipts=False):
    text = source(doc)
    subprocess.run(["lake", "build", "FormalEVM.Liquidity.HistoryWorld"], cwd=ROOT, check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder), str(ROOT / ".lake/build/lib/lean")]))
    env.setdefault("LEAN_NUM_THREADS", "2")

    def run(*args):
        p = subprocess.run(args, cwd=ROOT, env=env, text=True, capture_output=True)
        if p.returncode:
            raise ValueError(f"{args[0]} exited with {p.returncode}\n{p.stdout}{p.stderr}")
        return p.stdout

    def verify(module, theorem, src):
        path = folder / (module + ".lean")
        path.write_text(src)
        log = run("lean", "--trust=0", f"--root={folder}", "-o", path.with_suffix(".olean"), path)
        axioms = re.findall(rf"^'FormalEVM\.Liquidity\.Trace\.{theorem}' depends on axioms: \[([^\]]*)\]$", log, re.M)
        if len(axioms) != 1 or set(axioms[0].split(", ")) - ALLOWED:
            raise ValueError("Unexpected axioms\n" + log)
        log = run("leanchecker", "-v", module)
        if re.findall(r"^replaying (\S+)$", log, re.M) != [module]:
            raise ValueError("Missing replay\n" + log)

    verify(MODULE, "replay", text)
    reader = folder / "Read.lean"
    reader.write_text((SCRIPTS / "ReadLiquidityTrace.lean.in").read_text())
    log = run("lean", f"--root={folder}", reader)
    lines = re.findall("^REPLAY (.*)$", log, re.M)
    if len(lines) != 1:
        raise ValueError("Missing interpreter output\n" + log)
    rows = check(doc["calls"], json.loads(lines[0], object_pairs_hook=unique))
    if receipts:
        verify(RECEIPTS, "receipts", receipts_source(doc, rows))
    return text, rows


def evidence(files):
    digests = {name: hashlib.sha256(text.encode()).hexdigest() for name, text in files.items()}
    return f"Replayed {RECEIPTS}. SHA256 " + json.dumps(digests, sort_keys=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--receipts", action="store_true",
                        help="Also prove exact exits, gas, log counts and child frames by kernel reduction")
    args = parser.parse_args()
    args.output = args.output or WORK / (RECEIPTS if args.receipts else MODULE)
    try:
        doc = json.loads(args.trace.read_text(), object_pairs_hook=unique)
        WORK.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=WORK) as tmp:
            text, rows = prove(doc, Path(tmp), receipts=args.receipts)
            if args.receipts:
                proof = (Path(tmp) / f"{RECEIPTS}.lean").read_text()
        files = {f"{MODULE}.lean": text, "receipts.json": json.dumps(rows, indent=2) + "\n"}
        if args.receipts:
            files[f"{RECEIPTS}.lean"] = proof
        args.output.mkdir(parents=True, exist_ok=True)
        for name, contents in files.items():
            (args.output / name).write_bytes(contents.encode())
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        parser.error(str(err))
    print(f"Replayed {MODULE}. Checked {len(rows)} calls and {sum(len(r['children']) for r in rows)} children.")
    if args.receipts:
        print(evidence(files))
    print(f"Wrote proof and interpreter receipts to {args.output}")


if __name__ == "__main__":
    main()
