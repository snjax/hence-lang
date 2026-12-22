"""Compile a scalar transition system, synthesize Lean proofs and publish after kernel replay."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto_ambiguity
import auto_pack
import auto_parameter
from auto_ast import initial_plan
from inventory_boot import creation
import verify_auto as checker


def prepare(folder, raw, parsed, *, smt=None, pinned=None, router=None, fast_guards=True,
            weights=None, early_exits=False, pack=False, balance=True, failures=None, tails=False):
    checker.require_supported(parsed, direct=True)
    indexed = bool(parsed["ast"]["contract"].get("relations"))
    if indexed and (smt or pinned is not None or router is not None or not fast_guards or
                    weights is not None or early_exits or pack or not balance or failures or tails):
        raise ValueError("indexed Auto requires the standard unpinned linear router")
    fixed = banks = ()
    wide = {}
    if isinstance(pinned, auto_pack.Locked):
        wide = pinned.wide
        pinned, fixed, banks = pinned.slots, pinned.packing, pinned.banks
    if "constructor" in parsed:
        pinned = auto_parameter.reserve(parsed, pinned, wide.values())
    sys.path.insert(0, str(checker.ROOT))
    try:
        if indexed:
            from backend import auto_relation
            from auto_relation import describe, project, MAX_CAPACITY
            accesses, methods = project(parsed) if "constructor" in parsed else (describe(parsed), None)
            image = auto_relation.compile_ast(parsed, accesses, MAX_CAPACITY, pinned=pinned, methods=methods)
        else:
            from backend.auto import compile_ast
            image = compile_ast(parsed, smt=smt, pinned=pinned, router=router, fast_guards=fast_guards,
                                weights=weights, early_exits=early_exits, pack=pack, fixed=fixed,
                                balance=balance, failures=failures, banks=banks, existing_wide=wide)
            if tails:
                from backend import auto_tails
                image = auto_tails.merge(image, parsed["ast"]["contract"]["methods"])
    finally:
        sys.path.pop(0)
    plan = dict(slots=image.slots, entries=image.entries, mode=image.mode, derived=image.derived)
    if indexed:
        plan["relation"] = parsed["ast"]["contract"]["relations"][0]
        plan["capacity"] = MAX_CAPACITY
    if image.wide:
        plan["wide"] = image.wide
    if image.banks:
        plan["banks"] = list(image.banks)
    if image.packing:
        plan["packing"] = [vars(p) for p in image.packing]
    if "constructor" in parsed:
        init = auto_parameter.creation(parsed, image)
    else:
        boot = initial_plan(parsed["ast"]["contract"], image.slots, image.packing, image.banks)
        init = creation(boot, image.slots, image.runtime, reject=image.reject)
    (folder / "source.hence").write_bytes(raw)
    (folder / "abi.json").write_bytes(checker.obj(parsed["abi"]))
    (folder / "plan.json").write_bytes(checker.obj(plan))
    (folder / "runtime.hex").write_bytes(f"0x{image.runtime.hex()}\n".encode())
    (folder / "creation.hex").write_bytes(f"0x{init.hex()}\n".encode())


def previous(package):
    if package is None:
        return None
    plan = json.loads((package / "plan.json").read_bytes(), object_pairs_hook=checker.unique)
    if not isinstance(plan, dict) or not isinstance(plan.get("slots"), dict):
        raise ValueError("expected a scalar layout in plan.json")
    if "relation" in plan:
        raise ValueError("indexed Auto does not support layout upgrades")
    pairs = auto_pack.read(plan)
    wide = auto_pack.read_wide(plan, pairs)
    declared = checker.parse((package / "source.hence").read_bytes())["ast"]["contract"]["fields"]
    banks = auto_pack.bank_order(plan, declared)
    return auto_pack.Locked(plan["slots"], pairs, banks, wide) if pairs or banks or wide else plan["slots"]


def frontend(raw, candidate=None):
    """Only builds can reuse the ephemeral result of CLI discovery."""
    if candidate is None:
        return checker.require_supported(checker.parse(raw), direct=True)
    checker.require_source(raw)
    if bytes(candidate["raw"]) != raw:
        raise ValueError("source changed after profile selection")
    return checker.require_supported(candidate["parsed"], direct=True)


def build(source: Path, out: Path, *, smt=None, pinned=None, router=None, fast_guards=True,
          trust=None, candidate=None, pack=False, gas=False, cover=None):
    out = Path(out)
    if out.exists() or out.is_symlink():
        raise FileExistsError(out)
    raw = Path(source).read_bytes()
    parsed = frontend(raw, candidate)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        package = Path(tmp) / "auto"
        package.mkdir()
        with auto_ambiguity.diagnosing(raw, parsed, package):
            prepare(package, raw, parsed, smt=smt, pinned=pinned, router=router, fast_guards=fast_guards, pack=pack)
            checker.audit(package, raw, parsed, create=True, trust=trust, gas=gas, cover=cover)
        package.rename(out)
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--smt", choices=("z3", "cvc5"))
    parser.add_argument("--router", choices=("local", "fused", "compact", "linear", "grouped"))
    parser.add_argument("--pack", action="store_true")
    args = parser.parse_args()
    build(args.source, args.out, smt=args.smt, router=args.router, pack=args.pack)
