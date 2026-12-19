"""Fresh DSL edits and negative controls which reach Lean after successful assembly."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
import lake_build
from auto_ast import initial_plan
from auto_proof import generate
from auto_probe import Counterexample
from inventory_boot import creation
from verify_auto import ROOT, WORK, checked_image, literal, parse
from verify_fixed import ALLOWED


def sample(name):
    return (ROOT / f"examples/auto/{name}.hence").read_bytes()


def trial(folder, name, raw, *, fault=None, reject=False, reason="omega could not prove",
          smt=None, creation_fault=None, router=None, failures=None, tails=False, candidate=None):
    data = parse(raw)
    folder.mkdir()
    # Compile an alternative implementation, but always check its ABI, layout,
    # deployment and runtime against the original specification.
    source = raw if candidate is None else candidate
    plan = data if candidate is None else parse(source)
    auto.prepare(folder, source, plan, smt=smt, router=router, failures=failures, tails=tails)
    image = checked_image(folder, data)
    init = literal(folder, "creation.hex", 49152)
    if fault:
        fault(image)
        # Mutate runtime *inside* the deployment as well. A stale creation
        # suffix or manifest must not cause the intended rejection.
        boot = initial_plan(data["ast"]["contract"], image.slots)
        init = creation(boot, image.slots, image.runtime, reject=image.reject)
    if creation_fault:
        init = creation_fault(init)
    proof = folder / "AutoProof.lean"
    try:
        proof.write_text("\n".join(generate(raw, data, image, init)) + "\n")
    except Counterexample as ex:
        if not reject or reason != "counterexample":
            raise
        print(f"{name}   {len(image.runtime)} bytes   {ex}", flush=True)
        return image
    if reason == "counterexample":
        raise AssertionError(f"{name} expected a concrete discrepancy before symbolic search")
    result = lake_build.run(ROOT, "env", "lean", "--trust=0", str(proof),
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if reject:
        if result.returncode != 1 or reason not in result.stdout:
            raise AssertionError(f"{name} expected Lean error {reason!r}\n{result.stdout}")
    else:
        report = result.stdout.strip()
        assert not result.returncode, report
        assert report.startswith("'Hence.Generated.verified' depends on axioms: ["), report
        assert set(report.split("[")[1].removesuffix("]").split(", ")) <= ALLOWED, report
    print(f"{name}   {len(image.runtime)} bytes   {'rejected by Lean' if reject else 'proved'}",
          flush=True)
    return image


def raise_ceiling(image):
    # Change just the book guard. Keep selector dispatch and the accessor intact.
    guard = image.runtime.index(b"\x61\x27\x10", image.starts[1])
    rt = bytearray(image.runtime)
    rt[guard+2] += 1
    image.runtime = bytes(rt)


def main(full):
    WORK.mkdir(exist_ok=True)
    reserve = sample("Reserve")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        trial(base/"wrong", "Stricter invariant", reserve.replace(
            b"held <= 10000", b"held <= 9999"), reject=True)
        trial(base/"guard", "Incorrect instruction operand", reserve, fault=raise_ceiling, reject=True)
        trial(base/"edit", "Changed bound and selector",
              reserve.replace(b"10000", b"9999").replace(b"book(", b"occupy("))
        if full:
            product = sample("Product")
            trial(base/"rebate", "Broken product bound",
                  product.replace(b"997", b"1001"), reject=True)
            trial(base/"curve", "New rates and fields", product.replace(
                b"997", b"823").replace(b"Product", b"Market").replace(
                b" x", b" inventory").replace(b" y", b" reserve").replace(
                b"(x ", b"(inventory "))
            # v156() has selector 0x3b3c1400 and requires an explicit length test.
            short = trial(base/"suffix", "Trailing zero selector", b"""
contract Price {
  state quote: Nat
  external set(x: Nat) { quote = x }
  external view v156() = quote
}""")
            assert short.mode == "linear" and short.starts[1] == short.entries[1]+12
            large = trial(base/"large", "Four methods", reserve.replace(
                b"external book", b"external view booked() = held\n  external book"))
            assert large.mode != "linear"
            fields = trial(base/"fees", "Read a derived scalar", sample("Allocation").replace(
                b"external view available", b"external view accrued() = fees\n  external view available"))
            assert set(fields.slots) == {"free", "reserved"} and set(fields.derived) == {"fees"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    main(parser.parse_args().full)
