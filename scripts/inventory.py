"""Compile a declarative inventory into a verified package."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import inventory_boot
import inventory_code
import inventory_complement
import inventory_derived
import inventory_sized
import verify_inventory as checker


def assemble(parsed, order=None, router="auto", kept=None, derived=None):
    order = order or [m["name"] for m in parsed["methods"]]
    plan = dict(parsed, order=order, router="standard",
                layout={k: i for i, k in enumerate(parsed["slots"])})
    if derived is not None and (kept is not None or derived not in plan["slots"]):
        raise ValueError("Choose one declared field to derive, without --kept")
    if (kept is not None or derived is not None) and router == "standard":
        raise ValueError("Complementary storage requires the short router")
    if router != "standard":
        candidate = dict(plan, router="sized")
        if kept is not None:
            candidate.update(layout={kept: 0}, kept=kept)
        elif derived is not None:
            stored = (k for k in plan["slots"] if k != derived)
            candidate.update(layout={k: i for i, k in enumerate(stored)}, derived=derived)
        try:
            rt, candidate["offsets"], candidate["fail"] = inventory_sized.runtime(candidate)
        except ValueError:
            if router == "sized" or kept is not None or derived is not None:
                raise
        else:
            if derived is not None:
                init = inventory_derived.creation(candidate, rt)
            elif kept is not None:
                init = inventory_complement.creation(candidate, kept, rt)
            else:
                init = inventory_boot.creation(candidate, candidate["layout"], rt)
            return candidate, init, rt
    rt, plan["offsets"], plan["fail"] = inventory_code.runtime(plan, order=order)
    init = inventory_boot.creation(plan, plan["layout"], rt)
    return plan, init, rt


def prepare(folder, raw, parsed, order, router, kept, derived=None):
    plan, init, rt = assemble(parsed, order, router, kept, derived)
    (folder / "source.fem").write_bytes(raw)
    (folder / "plan.json").write_bytes(checker.obj(plan))
    (folder / "abi.json").write_bytes(checker.obj(plan["abi"]))
    for key, data in [("creation", init), ("runtime", rt)]:
        (folder / f"{key}.hex").write_text("0x" + data.hex() + "\n")
    checker.verify(folder, raw, parsed, create=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--order", nargs="+", help="priority order of all ABI methods")
    cli.add_argument("--router", choices=["auto", "standard", "sized"], default="auto")
    layout = cli.add_mutually_exclusive_group()
    layout.add_argument("--derive", help="compute this field as total minus the remaining fields")
    layout.add_argument("--kept", help="store just this field of a two-field inventory at slot zero")
    args = cli.parse_args()
    if args.out.exists() or args.out.is_symlink():
        cli.error("Output already exists")
    raw = args.source.read_bytes()
    parsed = checker.parse(raw)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.out.parent) as tmp:
        target = Path(tmp) / "package"
        target.mkdir()
        prepare(target, raw, parsed, args.order, args.router, args.kept, args.derive)
        target.rename(args.out)


if __name__ == "__main__":
    main()
