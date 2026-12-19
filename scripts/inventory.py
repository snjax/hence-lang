"""Compile a declarative inventory into a verified package."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import inventory_boot
import inventory_code
import inventory_complement
import inventory_derived
import inventory_sized
import inventory_profile
import verify_inventory as checker


def constant(plan):
    methods = plan["methods"]
    fields = plan["slots"]
    if (len(fields) != 1 or len(methods) != 1 or methods[0]["op"] != "read"
            or methods[0]["selector"] % 256 == 0 or plan["order"] != [methods[0]["name"]]):
        raise ValueError("Constant router requires one field and one view with nonzero last selector byte")
    tag = methods[0]["selector"].to_bytes(4, "big")
    result = inventory_boot.push(plan["total"]) + bytes.fromhex("5f5260205ff3")
    fail = 16 + len(result)
    plan.update(derived=fields[0], layout={}, router="constant", fail=fail,
                offsets={methods[0]["name"]: 16})
    rt = (bytes.fromhex("5f3560e01c63") + tag + bytes.fromhex("18341760") +
          bytes([fail, 0x57]) + result + bytes.fromhex("5b5f5ffd"))
    return plan, inventory_derived.creation(plan, rt), rt


def assemble(parsed, order=None, router="auto", kept=None, derived=None, *, first=None):
    order = order or [m["name"] for m in parsed["methods"]]
    slots = sorted(parsed["slots"], key=lambda x: x != first)
    plan = dict(parsed, order=order, router="standard",
                layout={k: i for i, k in enumerate(slots)})
    if derived is not None and (kept is not None or derived not in plan["slots"]):
        raise ValueError("Choose one declared field to derive, without --kept")
    if (kept is not None or derived is not None) and router == "standard":
        raise ValueError("Complementary storage requires the short router")
    if router == "constant":
        if kept is not None:
            raise ValueError("Constant router stores no fields")
        return constant(plan)
    if router != "standard":
        candidate = dict(plan, router="sized")
        if kept is not None:
            candidate.update(layout={kept: 0}, kept=kept)
        elif derived is not None:
            stored = (k for k in slots if k != derived)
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


def prepare(folder, raw, parsed, order, router, kept, derived=None, *, profile=None):
    if profile is None:
        plan, init, rt = assemble(parsed, order, router, kept, derived)
    else:
        if order or router != "auto" or kept is not None or derived is not None:
            raise ValueError("--profile chooses storage and routing. Omit all layout and order flags.")
        (plan, init, rt), report = inventory_profile.choose(parsed, profile, assemble)
        print(json.dumps(report, sort_keys=True), flush=True)
    (folder / "source.hence").write_bytes(raw)
    (folder / "plan.json").write_bytes(checker.obj(plan))
    (folder / "abi.json").write_bytes(checker.obj(plan["abi"]))
    for key, data in [("creation", init), ("runtime", rt)]:
        (folder / f"{key}.hex").write_text("0x" + data.hex() + "\n")
    checker.verify(folder, raw, parsed, create=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--profile", type=Path, help="choose layout and order for a sequence of transactions")
    cli.add_argument("--order", nargs="+", help="priority order of all ABI methods")
    cli.add_argument("--router", choices=["auto", "standard", "sized", "constant"], default="auto")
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
        profile = None
        if args.profile is not None:
            profile = json.loads(args.profile.read_bytes(), object_pairs_hook=checker.unique)
            if not isinstance(profile, dict):
                cli.error("Expected a profile object")
        prepare(target, raw, parsed, args.order, args.router, args.kept, args.derive, profile=profile)
        target.rename(args.out)


if __name__ == "__main__":
    main()
