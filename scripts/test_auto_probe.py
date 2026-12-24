"""Reproduce large mulDiv near misses without starting the symbolic search.

    python3 scripts/test_auto_probe.py --linked
"""
import argparse
from pathlib import Path
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from auto_ast import initial_plan
from auto_probe import Counterexample, boundaries, replay
from inventory_boot import creation
from test_auto import ROOT, WORK, auto, checked_image, parse
from test_auto_branches import ops
from test_auto_rounding import INVOICE, UNWRAPPED, NEAREST, WAD
from verify_auto import evidence

Q128 = INVOICE.replace(b"Invoice", b"Q128").replace(b"10^18", b"2^128")
ODD = NEAREST.replace(b"Nearest", b"Odd").replace(b"500000000000000000", b"123456789123456789")


def replace_push(image, old, new):
    code = image.runtime
    pos, = [(pc, op-0x5f) for pc, op in ops(code, image.starts[0])
            if 0x60 <= op <= 0x7f and int.from_bytes(code[pc+1:pc+op-0x5e], "big") == old]
    pc, width = pos
    return code[:pc+1] + new.to_bytes(width, "big") + code[pc+1+width:]


def rejection(folder, source, data, image, old, new):
    code = replace_push(image, old, new)
    assert code != image.runtime and len(code) == len(image.runtime)
    # Regenerate creation too. Do not rely on a stale manifest or old proof.
    boot = initial_plan(data["ast"]["contract"], image.slots)
    init = creation(boot, image.slots, code, reject=image.reject)
    (folder / "runtime.hex").write_text(f"0x{code.hex()}\n")
    (folder / "creation.hex").write_text(f"0x{init.hex()}\n")
    start = monotonic()
    try:
        evidence(folder, source, data, create=True)
    except Counterexample as e:
        print(f"{old} → {new}  {e}  {monotonic()-start:.2f}s", flush=True)
        return e.inputs
    raise AssertionError("missed concrete counterexample")


def peak():
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024


def negative(base):
    # Each case contains exactly one altered PUSH, independently of the name
    # or position of the literal. Also exercise a nonstandard rounding point.
    for name, source, faults in [
        ("ceiling", INVOICE, [(WAD-1, WAD-2), (WAD, WAD-1), (WAD, WAD+1)]),
        ("nearest", NEAREST, [(WAD//2, WAD//2-1), (WAD//2, WAD//2+1)]),
        ("other", ODD, [(123456789123456789, 123456789123456788)]),
        ("binary", Q128, [(2**128-1, 2**128-2), (2**128, 2**128+1)])]:
        folder = base / name
        folder.mkdir()
        data = parse(source)
        auto.prepare(folder, source, data)
        image = checked_image(folder, data)
        # Matching bytecode passes to the ordinary prover, with no probe
        # output in the certificate. A spurious hint alone cannot reject it.
        proof = evidence(folder, source, data, create=True)[2]
        assert b"discrepancy" not in proof
        before = peak()
        if name == "ceiling":
            assert not replay(source, image.runtime, 0, (1, 1))
        for old, new in faults:
            args = rejection(folder, source, data, image, old, new)
            if name == "ceiling" and old == WAD-1:
                assert args == (1, 1)
        if sys.platform.startswith("linux"):
            # A fresh Lake build may already have a higher peak.
            assert peak() <= max(before, 1536), peak()
    if sys.platform.startswith("linux"):
        print(f"Peak child RSS (including parser and Lake) {peak():.1f} MiB", flush=True)


def cli(base):
    for example in sorted((ROOT / "examples/rates").glob("*.hence")):
        subprocess.run([sys.executable, "scripts/hence_alpha.py", "explain", str(example),
                        "--engine", "auto"], cwd=ROOT, check=True)
    for label, source in [("Invoice", INVOICE), ("Unwrapped", UNWRAPPED.replace(b"Invoice", b"Unwrapped")),
                          ("Nearest", NEAREST), ("Q128", Q128),
                          ("Rates", (ROOT / "examples/rates/Rates.hence").read_bytes()),
                          ("Policy", (ROOT / "examples/rates/Policy.hence").read_bytes())]:
        path = base / f"{label}.hence"
        path.write_bytes(source)
        package = base / label
        subprocess.run([sys.executable, "scripts/hence_alpha.py", "build", str(path), str(package),
                        "--engine", "auto"], cwd=ROOT, check=True)
        assert (package / "source.hence").read_bytes() == source
        assert (package / "manifest.json").is_file()
        if source == INVOICE:
            # Keep the entire executable fixed. Replace both copies of the
            # requested source, so a trivial source comparison cannot suffice.
            for altered in (source.replace(b"wad - 1", b"wad - 2"),
                            source.replace(b"/ wad", b"/ (wad + 1)")):
                path.write_bytes(altered)
                (package / "source.hence").write_bytes(altered)
                result = subprocess.run([sys.executable, "scripts/hence_alpha.py", "verify", str(path),
                                         str(package), "--engine", "auto"], cwd=ROOT,
                                        capture_output=True, text=True)
                assert result.returncode == 1 and "DSL and EVM results on due(1, 1)" in result.stderr, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="also build positive packages via hence.py")
    args = parser.parse_args()
    # Non-coprime multiplier with unreachable target residue.
    numerator = ("add", ("mul", ("arg", 0), ("lit", 12)), ("lit", 5))
    residues = {(x*12+5) % WAD for x, in boundaries(numerator, WAD, 1)}
    assert {1, WAD-3} <= residues
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        negative(base)
        if args.linked:
            cli(base)


if __name__ == "__main__":
    main()
