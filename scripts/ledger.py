"""Build a ledger with a checked initial grant, ABI and reusable operation bodies."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from inventory_boot import push
import verify_ledger as checker


def kernel():
    # Explicit lazy import keeps the independent checker free of emission code.
    before = sys.path[:]
    try:
        sys.path.insert(0, str(checker.ROOT / "backend"))
        from ledger_kernel import kernel as shared
        return shared()
    finally:
        sys.path[:] = before


def push2(n):
    return b"\x61" + n.to_bytes(2, "big")


def formula(expr, grant):
    """Evaluate right operand first. The top stack item is the EVM left operand."""
    op, *args = expr
    if op == "lit":
        return push(args[0])
    if op == "shares":
        return push(grant or 0)
    if op == "units":
        return push(36 if args[0] else 4) + bytes.fromhex("35 60 02 01 54")
    code = {"add": 1, "mul": 2, "sub": 3, "div": 4}[op]
    return formula(args[1], grant) + formula(args[0], grant) + bytes([code])


def portion(expr):
    """Compute a proven fraction of the gross input using only stack operations."""
    op, *args = expr
    if op == "amount":
        return bytes.fromhex("60 44 35")
    if op == "rest":
        return portion(args[0]) + bytes.fromhex("60 44 35 03")
    if op != "fraction":
        raise ValueError("unknown allocation")
    base, k, d = args
    scale = (push(k), b"\x02") if k is not None else (b"", b"")
    return push(d) + scale[0] + portion(base) + scale[1] + b"\x04"


def distribution(expr, pc):
    # Check the gross balance first, then debit, then read each recipient.
    def credit(offset):
        return push(offset) + bytes.fromhex("35 60 02 01 80 54 82 01 90 55")

    tag = bytes.fromhex("ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef")
    return (bytes.fromhex("60 44 35 33 60 02 01 80 54 82 81 10") + push(pc["reject"])
            + bytes.fromhex("57 82 90 03 90 55") + portion(expr) + bytes.fromhex("80 91 03")
            + credit(4) + b"\x90" + credit(36) + bytes.fromhex("90 5f 52 7f") + tag
            + bytes.fromhex("60 04 35 33 82 60 20 5f a3 90 5f 52 60 24 35 33 90 91")
            + push2(pc["log"]))


def operand(spec):
    op, *payload = spec
    if op == "sender":
        return b"\x33"
    if op == "arg":
        return push(4 + 32 * payload[0]) + b"\x35"
    if op in {"lit", "addr"}:
        return push(payload[0])
    raise ValueError("unknown ledger operand")


def guard(spec, reject):
    cmp, left, right = spec
    deny = {"eq": b"\x14\x15", "ne": b"\x14", "lt": b"\x10\x15", "le": b"\x11"}
    return operand(right) + operand(left) + deny[cmp] + push(reject) + b"\x57"


def assemble(parsed):
    core, pc = kernel()
    destinations = {"send": "transfer", "spend": "transferFrom", "total": "totalSupply",
                    "balance": "balanceOf", "approve": "approve", "allowance": "allowance"}
    rows = parsed["methods"]
    start = len(core)
    fail = start + 11 * len(rows)
    tail = bytearray.fromhex("5b 5f 5f fd")
    cases = bytearray()
    offsets = {}
    for m in rows:
        offset = fail + len(tail)
        offsets[m["name"]] = offset
        cases += b"\x80\x63" + m["selector"].to_bytes(4, "big") + b"\x14" + push2(offset) + b"\x57"
        tail += b"\x5b\x60" + bytes([m["length"]]) + bytes.fromhex("36 10 34 17")
        tail += push2(pc["reject"]) + b"\x57"
        for condition in m.get("conditions", []):
            tail += guard(condition, pc["reject"])
        tail += b"\x50"
        if m["op"] == "word":
            tail += push(m["literal"]) + push2(pc["reply"])
        elif m["op"] in {"formula", "split"}:
            tail += bytes.fromhex("60 04 35")
            if m["op"] == "split" or m["pair"]:
                tail += bytes.fromhex("60 24 35 17")
            tail += bytes.fromhex("60 a0 1c") + push(pc["reject"]) + b"\x57"
            if m["op"] == "split":
                tail += distribution(m["expr"], pc)
            else:
                tail += formula(m["expr"], parsed["grant"]) + push2(pc["reply"])
        else:
            tail += push2(pc[destinations[m["op"]]])
        tail += b"\x56"
    plan = {**parsed, "start": start, "fail": fail, "offsets": offsets}
    return plan, bytes(core + cases + tail)


def creation(plan, runtime):
    prefix = bytes.fromhex("34 15 60 08 57 5f 5f fd 5b")
    if plan["grant"]:
        prefix += push(plan["grant"]) + bytes.fromhex("80 60 01 55 33 60 02 01 55")
    prefix += push(len(runtime)) + b"\x80"
    tail = bytes.fromhex("5f 39 5f f3")
    offset = len(prefix) + len(tail) + 2
    if offset >= 256:
        offset += 1
    return prefix + push(offset) + tail + runtime


def prepare(folder, raw, parsed):
    plan, rt = assemble(parsed)
    init = creation(plan, rt)
    (folder / "source.hence").write_bytes(raw)
    (folder / "plan.json").write_bytes(checker.obj(plan))
    (folder / "abi.json").write_bytes(checker.obj(plan["abi"]))
    (folder / "runtime.hex").write_bytes(f"0x{rt.hex()}\n".encode())
    (folder / "creation.hex").write_bytes(f"0x{init.hex()}\n".encode())


def build(source: Path, out: Path):
    out = Path(out)
    if out.exists() or out.is_symlink():
        raise FileExistsError(out)
    raw = Path(source).read_bytes()
    parsed = checker.parse(raw)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        package = Path(tmp) / "ledger"
        package.mkdir()
        prepare(package, raw, parsed)
        checker.audit(package, raw, parsed, create=True)
        package.rename(out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    build(args.source, args.out)
