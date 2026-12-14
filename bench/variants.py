"""Unverified assembly experiments. Rebuild every comparator and rerun every test."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

from compare import compare
import erc20
from run import chain, hexfile, isolated
import stable
import stable_stress
import v1
from v1 import BACKEND


def generator(name):
    # New module per experiment. Keep the normal generator and checked files intact.
    path = BACKEND / ("generate.py" if name == "token" else f"{name}.py")
    sys.path.insert(0, str(BACKEND))
    try:
        spec = spec_from_file_location(name + "_experiment", path)
        module = module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    finally:
        sys.path.pop(0)


def variant(name):
    gen = generator(name)
    changes = {}
    if name == "token":
        gen.OPS["MSIZE"] = 0x59
        for data in [b"FMT", b"Formal Token"]:
            # A single unaligned word ends at byte 64+n. It stores the length
            # at byte 63 followed by the bytes. Memory expands to 96 exactly.
            n = len(data)
            packed = int.from_bytes(bytes([n]) + data, "big")
            original = (f"32 0 STORE {n} 32 STORE {int.from_bytes(data, 'big')} "
                        f"{256-8*n} SHL 64 STORE 96 0 RETURN")
            changes[original] = f"32 0 STORE {packed} {32+n} STORE MSIZE 0 RETURN"
    elif name == "v1":
        # Stop on an occupied pool before testing the amounts. Keep the
        # storage access after the selector, value and length checks.
        changes["@reject JUMPI seed.body:"] = "@reject JUMPI seed.body: 1 SLOAD @reject JUMPI"
        guard = "36 LOAD ISZERO OR CALLER ADDRESS EQ OR @reject JUMPI"
        changes["1 SLOAD 4 LOAD ISZERO OR " + guard] = "4 LOAD ISZERO " + guard
    elif name == "stable":
        # WIDE computes [lo, (a*b mod (2^256-1)) - lo - borrow].
        # GE compares [xl,xh,yl,yh] using xh > yh or (xh == yh and xl >= yl).
        gen.WIDE = "0 NOT DUP3 DUP3 MULMOD SWAP2 MUL DUP1 DUP3 LT SWAP1 DUP1 SWAP3 SUB SUB"
        gen.GE = "DUP3 DUP2 LT SWAP3 EQ SWAP2 SWAP3 LT ISZERO AND OR"
        # After all neighbour trials have run, skip calculating and discarding
        # an extra neighbour on every bisection step. Keep both trial points.
        changes["DUP2 1 ADD @near JUMP yes: DEST SWAP1 POP 1 DUP2 SUB near: DEST"] = (
            "DUP3 ISZERO @loop JUMPI DUP2 1 ADD @near JUMP yes: DEST SWAP1 POP "
            "DUP3 ISZERO @loop JUMPI 1 DUP2 SUB near: DEST")
        changes["DUP4 ISZERO @drop JUMPI SWAP3 1 SWAP1 SUB SWAP3"] = "SWAP3 1 SWAP1 SUB SWAP3"
    else:
        raise ValueError(name)

    class Alternate(gen.Image):
        def emit(self, text):
            super().emit(changes.pop(text, text))

    gen.Image = Alternate
    artifacts = gen.artifacts()
    assert not changes, changes
    return tuple(bytes.fromhex(artifacts[f"{name}.{key}.hex"][2:]) for key in ("creation", "runtime"))


def benchmark(name):
    print(f"{name} (experimental rows have no Lean certificate)", flush=True)
    image = variant(name)
    if name == "token":
        regular = [hexfile(BACKEND / f"token.{key}.hex") for key in ("creation", "runtime")]
        report = erc20.run(*regular, verify_identity=False, experiment=image)
    elif name == "v1":
        report = v1.run(experiment=image)
    else:
        report = stable.run(experiment=image)
        with chain.anvil() as rpc:
            pool = stable.Profile(rpc)
            with isolated(rpc):
                result = stable_stress.stress(pool, *image)
            assert result == stable_stress.stress(pool, *stable_stress.image(False))
            report["experimental_stress"] = dict(steps=100, settled=result[0])
    regular, modified, *baselines = report["results"]
    assert regular["settings"] == ["candidate"] and modified["settings"] == ["experimental"]
    assert sum(len(r["settings"]) for r in baselines) == 17
    # A rewrite need not improve unrelated operations. Compare both against
    # the same compiler outputs, including every setting with identical bytes.
    print("candidate")
    compare([regular, *baselines])
    print("experimental")
    compare([modified, *baselines], require_group_win=True, require_call_win=True)
    return report


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    names = ["stable", "v1", "token"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=[*names, "all"], default="all")
    parser.add_argument("--check", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = {name: benchmark(name) for name in (names if args.profile == "all" else [args.profile])}
    if args.check and report != json.loads(args.check.read_text()):
        raise ValueError(f"measurement changed from {args.check}")
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
