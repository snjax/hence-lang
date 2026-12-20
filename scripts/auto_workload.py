"""Read weighted transactions or import the scalar comparison bench's case stream."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from verify_auto import obj, unique


def natural(x, upper, field):
    if type(x) is not int or not 0 <= x <= upper:
        raise ValueError(f"{field} must be an integer in 0..{upper}")
    return x


def octets(x, field):
    if not isinstance(x, str) or not re.fullmatch(r"0x(?:[a-fA-F0-9]{2}){0,16384}", x):
        raise ValueError(f"expected hex bytes (0x...) for {field}")
    return x.lower()


def record(x, keys, kind):
    if not isinstance(x, dict) or set(x) - keys:
        raise ValueError(f"invalid {kind} or unknown field")


def canonical(types):
    return "(" + ",".join(canonical(t["components"]) if t["type"] == "tuple" else t["type"]
                          for t in types) + ")"


def arguments(types, args, users):
    if not isinstance(args, list) or len(args) != len(types):
        raise ValueError(f"expected {len(types)} arguments")
    words = []
    for ty, x in zip(types, args):
        if ty["type"] == "tuple":
            words.append(arguments(ty["components"], x, users))
            continue
        ty = ty["type"]
        if ty == "bool" and type(x) is bool:
            n = int(x)
        elif ty == "address":
            if isinstance(x, dict) and set(x) == {"account"}:
                x = users[natural(x["account"], 9, "account")]
            if len(octets(x, "address")) != 42:
                raise ValueError("expected 20 address bytes")
            n = int(x, 16)
        elif ty == "uint256":
            if isinstance(x, str) and re.fullmatch(r"0x[a-fA-F0-9]{1,64}", x):
                x = int(x, 16)
            n = natural(x, 2**256-1, "uint256")
        else:
            raise ValueError(f"invalid argument for {ty}")
        words.append(f"{n:064x}")
    return "".join(words)


def decode(raw, parsed, users, source):
    """Use the ABI and selectors emitted by the Lean frontend."""
    if not 0 < len(raw) <= 1024**2:
        raise ValueError("expected 1..1048576 workload bytes")
    data = json.loads(raw, object_pairs_hook=unique)
    record(data, {"version", "source_sha256", "deployWeight", "creator", "constructor", "calls"}, "workload")
    if type(data.get("version")) is not int or data["version"] != 1:
        raise ValueError("expected workload version 1")
    if "source_sha256" in data and data["source_sha256"] != sha256(source).hexdigest():
        raise ValueError("workload was recorded for a different source")
    creator = natural(data.get("creator", 0), 9, "creator")
    deploy = natural(data.get("deployWeight", 1), 10**9, "deployWeight")
    abi = parsed["abi"]
    ctor = next((m["inputs"] for m in abi if m["type"] == "constructor"), [])
    suffix = arguments(ctor, data.get("constructor", []), users)
    functions = [m for m in abi if m["type"] == "function"]
    methods = {}
    for m, tag in zip(functions, parsed["selectors"], strict=True):
        signature = m["name"] + canonical(m["inputs"])
        for key in (m["name"], signature):
            methods[key] = None if key in methods else (tag, m["inputs"])
    if not isinstance(data.get("calls"), list) or len(data["calls"]) > 128:
        raise ValueError("expected a list of at most 128 calls")
    calls = {}
    for i, case in enumerate(data["calls"]):
        record(case, {"name", "sender", "method", "args", "input", "value", "weight", "expect", "output"}, "call")
        name = case.get("name", f"tx{i+1}")
        if not isinstance(name, str) or not re.fullmatch(r"[\w.-]{1,80}", name) or name in calls:
            raise ValueError("expected a distinct call name (letters, digits, dots, underscores, hyphens)")
        if "input" in case:
            if "method" in case or "args" in case:
                raise ValueError("input cannot be combined with method or args")
            calldata = octets(case["input"], "input")
        else:
            key = case.get("method")
            if not isinstance(key, str) or not methods.get(key):
                raise ValueError(f"{name}: unknown or ambiguous method")
            tag, types = methods[key]
            calldata = f"0x{tag:08x}" + arguments(types, case.get("args", []), users)
        if "expect" in case and case["expect"] not in ("success", "revert"):
            raise ValueError("expect must be success or revert")
        calls[name] = dict(input=calldata, sender=natural(case.get("sender", 0), 9, "sender"),
                           value=natural(case.get("value", 0), 10**18, "value"),
                           weight=natural(case.get("weight", 1), 10**9, "weight"),
                           expect=case.get("expect"), output=octets(case["output"], "output")
                           if "output" in case else None)
    if not deploy and not any(c["weight"] for c in calls.values()):
        raise ValueError("at least one weight must be positive")
    return dict(creator=creator, deployWeight=deploy, arguments="0x"+suffix, calls=calls)


def imported(raw, name):
    # auto_compare.measure executes each case once, alternating accounts 0/1.
    # Preserve insertion order. Ignore benchmark gas and measure fresh receipts.
    bench = json.loads(raw, object_pairs_hook=unique)
    if not isinstance(bench, dict) or bench.get("hardfork") != "Cancun":
        raise ValueError("expected Cancun scalar benchmark")
    try:
        table = bench[name]
        digest = table["source_sha256"][f"examples/auto/{name}.hence"]
        cases = []
        for i, (label, tx) in enumerate(table["cases"].items()):
            if "accessList" in tx:
                raise ValueError("scalar workload import does not support accessList")
            if type(tx["status"]) is not bool:
                raise ValueError("invalid status")
            cases.append(dict(name=label, sender=i % 2, input=tx["input"], value=tx["value"],
                              expect="success" if tx["status"] else "revert", output=tx["output"]))
    except (AttributeError, KeyError, TypeError) as exc:
        raise ValueError("expected a scalar bench contract and transaction cases") from exc
    return obj(dict(version=1, source_sha256=digest, calls=cases))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bench", type=Path)
    cli.add_argument("contract")
    cli.add_argument("--out", required=True, type=Path)
    args = cli.parse_args()
    try:
        payload = imported(args.bench.read_bytes(), args.contract)
        with args.out.open("xb") as file:
            file.write(payload)
    except (ValueError, OSError) as error:
        cli.error(str(error))
