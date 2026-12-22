"""Check exact share pricing in the DSL and on different bytecode implementations."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import ratio_property as ratio
from property_proof import ROOT, WORK, parse
from test_property import rejected, reject_weak_package

SOURCE = ROOT / "examples/auto/ShareLedger.hence"


def deposit(folder):
    # No explicit guard on supply. At zero supply the mint necessarily
    # returns zero, so this step cannot restart a closed ledger.
    raw = b"""contract Deposit {
      state assets, issued: UInt
      external deposit(amount: UInt) {
        let n = max ? { n * assets <= amount * issued }
        issued += n
        assets += amount
      }
    }"""
    ratio.prove(raw, "assets", "issued", folder / "Deposit.lean")
    overissue = raw.replace(b"max ?", b"min ?").replace(b"<=", b">=")
    rejected(lambda: ratio.prove(overissue, "assets", "issued"), "omega could not prove")


def model(folder):
    path = folder / "Share.lean"
    cli = [sys.executable, "-B", "scripts/hence.py", "prove", SOURCE,
           "--nondecreasing-ratio", "assets", "issued"]
    subprocess.run([*cli, "--out", path], cwd=ROOT, check=True)
    proof = path.read_text()
    raw = SOURCE.read_bytes()
    assert f"def source : List Nat := {list(raw)}" in proof
    assert "import Hence.IR" not in proof and "import Hence.EVM" not in proof
    # A proof for the reciprocal would have a different type.
    abi = parse(raw, b"assets")["abi"]
    rejected(lambda: ratio.certify(raw, "issued", "assets", abi, proof), "type mismatch")
    for name in ("assets", "missing"):
        try:
            ratio.prove(raw, "assets", name)
        except ValueError as e:
            assert "UInt fields" in str(e)
        else:
            raise AssertionError("expected distinct declared fields")
    for change in (
        raw.replace(b"min ? { due * issued >=", b"max ? { due * issued <="),
        raw.replace(b"max ? { amount * issued <=", b"min ? { amount * issued >="),
        raw.replace(b"min ? { cost * assets >=", b"max ? { cost * assets <="),
        # Cross multiplication alone would allow issuing shares at zero reserves
        # after a complete burn. A denominator of zero must stay zero.
        b"contract Revive { state assets, issued: UInt external free() { assets += 0 issued += 1 } }",
    ):
        assert change != raw
        failed = folder / "False.lean"
        rejected(lambda: ratio.prove(change, "assets", "issued", failed), "omega could not prove")
        assert not failed.exists()
    print("Rejected reciprocal, invalid fields, three wrong roundings and reopening at zero", flush=True)
    return proof, abi


def linked(folder, proof, abi):
    import auto
    raw = SOURCE.read_bytes()
    images = set()
    for mode in (None, "linear"):
        bundle = auto.build(SOURCE, folder / (mode or "default"), router=mode)
        images.add((bundle / "runtime.hex").read_bytes())
        ratio.certify(raw, "assets", "issued", abi, proof, bundle)
    assert len(images) == 2
    reject_weak_package(lambda: ratio.certify(raw, "assets", "issued", abi, proof, bundle))
    print("Verified one source proof on two different runtime images", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        deposit(folder)
        proof, abi = model(folder)
        if args.linked:
            linked(folder, proof, abi)
