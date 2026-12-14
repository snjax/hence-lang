"""Uncertified compact Inventory router proposals for differential measurements."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory


def push(value):
    width = (value.bit_length() + 7) // 8
    return bytes([95 + width]) + value.to_bytes(width, "big")


def boot(plan, runtime):
    """Minimal-width loader matching the original Inventory creation layout."""
    init = bytes.fromhex("34156008575f5ffd5b")
    for name, amount in plan["initial"]:
        if amount:
            init += push(amount) + push(plan["layout"][name]) + b"\x55"
    init += push(len(runtime)) + b"\x80"
    offset = 0
    while offset != len(init) + len(push(offset)) + 4:
        offset = len(init) + len(push(offset)) + 4
    return init + push(offset) + bytes.fromhex("5f395ff3") + runtime


def guarded(plan, *, push0=True):
    """Check calldata length before the move chain. Preserve selector on every path."""
    return compact(plan, multiply=False, push0=push0)


def multiplied(plan, *, push0=False):
    """Replace the selector with zero on a short move. No move can have tag 0."""
    return compact(plan, multiply=True, push0=push0)


def compact(plan, *, multiply, push0):
    """Return (runtime, body PCs, reject PC) for the short-jump profile."""
    reads = [m for m in plan["methods"] if m["op"] == "read"]
    moves = [m for m in plan["methods"] if m["op"] == "move"]
    methods = reads + moves
    if not methods or len(methods) != len(plan["methods"]):
        raise ValueError("expected a nonempty list of reads and moves")
    if any(m["selector"] % 256 == 0 for m in reads):
        raise ValueError("read selector needs a nonzero final byte")
    if multiply and any(m["selector"] == 0 for m in moves):
        raise ValueError("zero move selector cannot be a short-input sentinel")
    if len({m["selector"] for m in methods}) != len(methods):
        raise ValueError("ambiguous selector")
    if len({m["name"] for m in methods}) != len(methods):
        raise ValueError("duplicate name")

    def slot(name):
        k = plan["layout"][name]
        return b"\x5f" if push0 and k == 0 else bytes([96, k])

    # Jump targets of all nonterminal arms point at a JUMPDEST immediately
    # before the reported body PC. The terminal arm falls through to its body.
    fail = object()
    labels, fixups, body_pc = {}, {}, {}
    buf = bytearray()

    def jump_if(target):
        fixups[len(buf) + 1] = target
        buf.extend(bytes.fromhex("600057"))

    def body(m):
        body_pc[m["name"]] = len(buf)
        src = slot(m["src"])
        if m["op"] == "read":
            buf.extend(src + bytes.fromhex("545f5260205ff3"))
            return
        dst = slot(m["dst"])
        buf.extend(bytes.fromhex("600435") + src + bytes.fromhex("54818110"))
        jump_if(fail)
        buf.extend(bytes.fromhex("819003") + src + b"\x55" + dst + b"\x54\x01" + dst + b"\x55\x00")

    buf.append(0x34)
    jump_if(fail)
    buf.extend(bytes.fromhex("5f3560e01c"))
    for i, m in enumerate(methods):
        if i == len(reads):
            if multiply:
                buf.extend(bytes.fromhex("6023361102"))
            else:
                buf.extend(bytes.fromhex("60243610"))
                jump_if(fail)
        buf.extend(bytes.fromhex("8063") + m["selector"].to_bytes(4, "big"))
        terminal = i == len(methods) - 1
        buf.append(0x18 if terminal else 0x14)
        jump_if(fail if terminal else m["name"])
    body(methods[-1])
    labels[fail] = len(buf)
    buf.extend(bytes.fromhex("5b5f5ffd"))
    for m in methods[:-1]:
        labels[m["name"]] = len(buf)
        buf.append(0x5b)
        body(m)
    if max(labels.values()) > 255:
        raise ValueError("target does not fit PUSH1")
    for pc, target in fixups.items():
        buf[pc] = labels[target]
    return bytes(buf), body_pc, labels[fail]


def main():
    from inventory import report, run

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--multiply", action="store_true")
    parser.add_argument("--push0", action=argparse.BooleanOptionalAction, default=None)
    parser.add_argument("--candidate-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    with TemporaryDirectory() as tmp:
        p = Path(tmp)
        for name in ("plan.json", "source.fem", "abi.json"):
            (p/name).write_bytes((args.package/name).read_bytes())
        plan = json.loads((p/"plan.json").read_bytes())
        mode = multiplied if args.multiply else guarded
        options = {} if args.push0 is None else {"push0": args.push0}
        rt, offsets, reject = mode(plan, **options)
        for key, data in (("runtime", rt), ("creation", boot(plan, rt))):
            (p/f"{key}.hex").write_text("0x"+data.hex()+"\n")
        print("Experimental bytes without a certificate")
        print(json.dumps(dict(runtime=rt.hex(), body=offsets, fail=reject)))
        print(report(run(p, None, args.candidate_only)), end="")


if __name__ == "__main__":
    main()
