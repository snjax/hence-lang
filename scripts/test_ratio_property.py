"""Check exact share pricing in the DSL and on different bytecode implementations."""
import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import ratio_property as ratio
from property_proof import ROOT, WORK, parse
from test_hence import run
from test_property import rejected, reject_weak_package

SOURCE = ROOT / "examples/auto/ShareLedger.hence"
CLAIM = "--nondecreasing-ratio", "assets", "issued"


def native_report(path, *scopes):
    sidecar = path.with_name(path.name + ".trust.json")
    report = json.loads(sidecar.read_bytes())
    assert report["sourceProofSHA256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    assert report["policy"] == "native" and report["theorem"] == "Hence.Request.delivered"
    assert {row["provider"] for row in report["additional"]} == {"native_decide"}
    assert {row["name"].split(".")[1] for row in report["additional"]} == set(scopes)
    return sidecar, report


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

    src = folder / "Deposit.hence"
    src.write_bytes(raw)
    path = folder / "Native.lean"
    flags = "prove", src, *CLAIM, "--out", path
    native = *flags, "--trust", "native"
    run(folder, *native)
    sidecar, report = native_report(path, "ModelCertificate")
    saved = path.read_bytes(), sidecar.read_bytes()
    assert saved[0].replace(b"native_decide", b"decide +kernel") == (folder / "Deposit.lean").read_bytes()
    run(folder, *native, "--check", contains="native replay")
    assert saved == (path.read_bytes(), sidecar.read_bytes())
    run(folder, *flags, "--check", success=False, contains="unexpected trust report")
    for policy in ("z3", "cvc5"):
        run(folder, *flags, "--trust", policy, "--check", success=False, contains="strict or native")
    report["additional"].pop()
    sidecar.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    run(folder, *native, "--check", success=False, contains="trust report differs")
    failed = folder / "Overissue.lean"
    rejected(lambda: ratio.prove(overissue, "assets", "issued", failed, trust="native"),
             "omega could not prove")
    assert not failed.exists() and not (folder / "Overissue.lean.trust.json").exists()
    print("Replayed a native deposit and rejected over-issuance and a stripped report", flush=True)


def model(folder):
    path = folder / "Share.lean"
    run(folder, "prove", SOURCE, *CLAIM, "--out", path)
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
    native_proofs = set()
    for mode in (None, "linear"):
        name = mode or "default"
        bundle = auto.build(SOURCE, folder / name, router=mode)
        images.add((bundle / "runtime.hex").read_bytes())
        ratio.certify(raw, "assets", "issued", abi, proof, bundle)

        native = auto.build(SOURCE, folder / (name + "-native"), router=mode, trust="native")
        assert (native / "runtime.hex").read_bytes() == (bundle / "runtime.hex").read_bytes()
        path = folder / (name + ".lean")
        flags = "prove", SOURCE, *CLAIM, "--package", native
        request = *flags, "--trust", "native", "--out", path
        run(folder, *request, contains="each World receipt")
        native_report(path, "ModelCertificate", "Generated")
        native_proofs.add(path.read_bytes())
    assert len(images) == 2 and len(native_proofs) == 1
    reject_weak_package(lambda: ratio.certify(raw, "assets", "issued", abi, proof, bundle))
    run(folder, *request, "--check", contains="native replay")
    run(folder, *flags, "--out", folder / "Share.lean", "--check",
        success=False, contains="unexpected package contents")
    # Even a semantically identical manifest must match the fresh audit byte for byte.
    manifest = native / "manifest.json"
    manifest.write_bytes(manifest.read_bytes() + b"\n")
    run(folder, *request, "--check", success=False, contains="trust report or manifest differs")
    print("Verified strict and native proofs on two different runtime images", flush=True)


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
