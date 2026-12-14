"""Compile a declarative inventory into a verified package."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import inventory_boot
import inventory_code
import verify_inventory as checker


def assemble(parsed, order=None):
    order = order or [m["name"] for m in parsed["methods"]]
    plan = dict(parsed, order=order, router="standard",
                layout={k: i for i, k in enumerate(parsed["slots"])})
    rt, plan["offsets"], plan["fail"] = inventory_code.runtime(plan, order=order)
    init = inventory_boot.creation(plan, plan["layout"], rt)
    return plan, init, rt


def prepare(folder, raw, parsed, order):
    plan, init, rt = assemble(parsed, order)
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
    args = cli.parse_args()
    if args.out.exists() or args.out.is_symlink():
        cli.error("Output already exists")
    raw = args.source.read_bytes()
    parsed = checker.parse(raw)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.out.parent) as tmp:
        target = Path(tmp) / "package"
        target.mkdir()
        prepare(target, raw, parsed, args.order)
        target.rename(args.out)


if __name__ == "__main__":
    main()
