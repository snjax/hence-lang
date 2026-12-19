"""Uncertified compact Inventory router proposals for differential measurements."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import inventory_boot
import inventory_complement
sys.path.pop(0)


def boot(plan, runtime):
    if plan.get("kept") is not None:
        return inventory_complement.creation(plan, plan["kept"], runtime)
    return inventory_boot.creation(plan, plan["layout"], runtime)


def guarded(plan, *, push0=True):
    """Check calldata length before the move chain. Preserve selector on every path."""
    return compact(plan, multiply=False, push0=push0)


def multiplied(plan, *, push0=False):
    """Replace the selector with zero on a short move. No move can have tag 0."""
    return compact(plan, multiply=True, push0=push0)


def sized(plan, *, push0=True):
    """Skip the move chain on calls with less than one ABI argument word."""
    return compact(plan, multiply=False, push0=push0, skip_moves=True)


def compact(plan, *, multiply, push0, skip_moves=False):
    """Return (runtime, body PCs, reject PC) for the short-jump profile."""
    by_name = {m["name"]: m for m in plan["methods"]}
    order = plan.get("order", list(by_name))
    if sorted(order) != sorted(by_name):
        raise ValueError("order must contain each method exactly once")
    reads = [by_name[k] for k in order if by_name[k]["op"] == "read"]
    moves = [by_name[k] for k in order if by_name[k]["op"] == "move"]
    if skip_moves and not reads:
        raise ValueError("size router requires at least one read")
    methods = moves + reads if skip_moves else reads + moves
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
        if plan.get("kept") is not None:
            # The complement body includes an embedded PUSH1 fail for transfers.
            # Defer patching it until the shared reject block has been laid out.
            origin = len(buf)
            code = inventory_complement.body(plan, plan["kept"], m, 0)
            if m["op"] == "move":
                if code[-8:-4] != bytes.fromhex("10600057"):
                    raise ValueError("unexpected complement guard format")
                fixups[origin + len(code) - 6] = fail
            buf.extend(code)
            return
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
    read_pc = object()
    if skip_moves:
        buf.extend(bytes.fromhex("60243610"))
        jump_if(read_pc)
    for i, m in enumerate(methods):
        if skip_moves and i == len(moves):
            labels[read_pc] = len(buf)
            buf.append(0x5b)
        if not skip_moves and i == len(reads):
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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--multiply", action="store_true")
    mode.add_argument("--size", action="store_true")
    parser.add_argument("--order", nargs="+", help="permutation of method names before grouping by arity")
    parser.add_argument("--kept", help="store this field only in a two-slot plan")
    parser.add_argument("--push0", action=argparse.BooleanOptionalAction, default=None)
    parser.add_argument("--candidate-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    with TemporaryDirectory() as tmp:
        p = Path(tmp)
        for name in ("plan.json", "source.hence", "abi.json"):
            (p/name).write_bytes((args.package/name).read_bytes())
        plan = json.loads((p/"plan.json").read_bytes())
        if args.kept:
            plan["kept"] = args.kept
            plan["layout"] = {args.kept: 0}
        plan["router"] = "sized" if args.size else "multiplied" if args.multiply else "guarded"
        methods = {m["name"]: m for m in plan["methods"]}
        order = args.order or plan.get("order", methods)
        if sorted(order) != sorted(methods):
            parser.error("--order must contain each method exactly once")
        plan["order"] = sorted(order, key=lambda k: methods[k]["op"] != "read", reverse=args.size)
        (p/"plan.json").write_text(json.dumps(plan))
        mode = sized if args.size else multiplied if args.multiply else guarded
        options = {} if args.push0 is None else {"push0": args.push0}
        rt, offsets, reject = mode(plan, **options)
        for key, data in (("runtime", rt), ("creation", boot(plan, rt))):
            (p/f"{key}.hex").write_text("0x"+data.hex()+"\n")
        print("Experimental bytes without a certificate")
        print(json.dumps(dict(runtime=rt.hex(), body=offsets, fail=reject)))
        print(report(run(p, None, args.candidate_only, draft=True)), end="")


if __name__ == "__main__":
    main()
