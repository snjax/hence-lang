"""Check account issuance, optional packaged executions and their self-contained exports."""
import argparse
import re
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_source_book import SOURCE, ROOT, with_errors
from test_hence import run


def test(folder, name, text, *, rejection=None):
    path, out = folder / (name + ".hence"), folder / (name + ".lean")
    path.write_text(text)
    proc = subprocess.run([sys.executable, "-B", "scripts/hence.py", "prove", path,
                           "--conserves-supply", "--out", out], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if rejection:
        if not proc.returncode or out.exists() or rejection not in proc.stdout or "Proved for" in proc.stdout:
            raise AssertionError(proc.stdout)
        print(f"Rejected {name}", flush=True)
        return
    if proc.returncode or "Hence.SourceClaim.issuedSupply" not in proc.stdout:
        raise AssertionError(proc.stdout)
    proof = out.read_text()
    # check.check_imports also rejects transitive backend imports from DSL modules.
    imports = re.findall(r"^import (Hence[.\w]+)", proof, re.MULTILINE)
    if (f"def raw : List Nat := {list(path.read_bytes())}" not in proof
            or not imports or not all(m.startswith("Hence.DSL.") for m in imports)):
        raise AssertionError("unbound or bytecode-dependent claim")
    print(f"Checked {name}", flush=True)


def check_reuse(folder, *, linked=False):
    source, proof = folder / "Token.hence", folder / "Token.lean"
    raw = source.read_bytes()
    saved = proof.read_bytes(), proof.stat().st_mtime_ns
    cmd = "prove", source, "--conserves-supply", "--check"
    replay = *cmd, "--out", proof
    run(folder, *cmd, success=False, contains="--check requires --out")
    run(folder, *replay, contains="Verified existing supply property proof with strict replay")
    # A finite allowance at the maximum changes economics but preserves issuance.
    edited = raw.replace(b"if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
                         b"limit(owner, spender) -= amount")
    assert edited != raw
    test(folder, "Finite", edited.decode())
    source.write_bytes(edited)
    run(folder, *replay, success=False, contains="proof differs")
    source.write_bytes(raw)
    sidecar = proof.with_name(proof.name + ".trust.json")
    sidecar.write_text("{}")
    run(folder, *replay, "--package", folder / "unused", "--trust", "native",
        success=False, contains="unexpected trust report")
    sidecar.unlink()
    marker = folder / "executed"
    extra = f'\n#eval IO.FS.writeFile "{marker}" "supplied code"\n'.encode()
    edited_proof = folder / "Other.lean"
    edited_proof.write_bytes(saved[0] + extra)
    run(folder, *cmd, "--out", edited_proof, success=False, contains="proof differs")
    alias = folder / "Alias.lean"
    alias.symlink_to(proof)
    run(folder, *cmd, "--out", alias, success=False, contains="expected a regular file")
    assert not marker.exists()
    print("Rejected stale economics, extra trust report and appended Lean code", flush=True)
    if linked:
        direct, guarded = folder / "direct", folder / "guarded"
        for package, flags in ((direct, ()), (guarded, ("--guarded",))):
            run(folder, "build", source, package, "--trust", "native", *flags)
            result = run(folder, *replay, "--package", package, "--trust", "native",
                         contains="StoredSupply verified")
            assert "Verified existing supply property proof with strict replay" in result
            assert "Verified package using native replay. No extra trusted facts." in result
            assert "LP.Separate and PairHistory.Covers" in result
        assert (direct / "abi.json").read_bytes() == (guarded / "abi.json").read_bytes()
        assert (direct / "runtime.hex").read_bytes() != (guarded / "runtime.hex").read_bytes()
        # The same model proof cannot excuse an implementation substitution.
        shutil.copyfile(guarded / "creation.hex", direct / "creation.hex")
        run(folder, *replay, "--package", direct, "--trust", "native", success=False,
            contains="creation.hex differs")
        print("Transferred one proof to direct and guarded code and rejected mixed images", flush=True)
    assert (proof.read_bytes(), proof.stat().st_mtime_ns) == saved and not sidecar.exists()


def check_delivery(folder, package, model):
    import hashlib
    import json
    path, out = folder / "Update.hence", folder / "Delivered.lean"
    args = [sys.executable, "-B", "scripts/hence.py", "prove", path, "--conserves-supply",
            "--package", package, "--trust", "native", "--out", out]
    path.write_bytes(SOURCE.read_bytes() + b"\n")
    sidecar = out.with_name(out.name + ".trust.json")
    bad = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not bad.returncode or "differs" not in bad.stdout or out.exists() or sidecar.exists():
        raise AssertionError(bad.stdout)
    path.write_bytes(SOURCE.read_bytes())
    proc = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (proc.returncode or "StoredSupply verified" not in proc.stdout
            or "Full account book histories still require LP.Separate and PairHistory.Covers" not in proc.stdout):
        raise AssertionError(proc.stdout)
    trust = json.loads(sidecar.read_bytes())
    assert trust["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert trust["theorem"] == "Hence.Request.delivered"
    original = json.loads((package / "trust.json").read_bytes())
    assert original["additional"] == trust["additional"]
    text = out.read_text()
    assert model.read_text() in text
    assert "∧ SupplyDelivery ∧ StoredSupply" in text
    stored = text.split("def StoredSupply : Prop :=", 1)[1].split("theorem", 1)[0]
    assert "storage 0 = EVM.read 32 data" in stored and "storage (1 + k)" in stored
    assert "IR.Auto.Coverage.Direct request.addr" in stored
    for premise in ("LP.Separate", "PairHistory.Covers", "LP.Scope", "SupportedSeries"):
        assert premise not in stored
    result = subprocess.run(["lake", "env", "lean", "--trust=0", out], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "sorryAx" in result.stdout or "Hence.Request.delivered" not in result.stdout:
        raise AssertionError(result.stdout)
    for entry in trust["additional"]:
        assert entry["name"].removeprefix("Hence.") in result.stdout, entry
    print(f"Checked deployment, trust export and stale-source rejection for {package}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true",
                        help="transfer one strict proof to two fresh native implementations")
    parser.add_argument("--package", action="append", type=Path, default=[],
                        help="also replay a Token.hence package built with --trust native")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        # The projection tactic must fail for a measure, ordinary slot or
        # invariant that changes under replacement of the paired table.
        import lake_build
        lake_build.build("Hence.IR.Auto.Batch.PairProjection", stdout=subprocess.DEVNULL)
        subprocess.run(["lake", "env", "lean", "--trust=0", "tests/FixedPairProjection.lean"],
                       cwd=ROOT, check=True)
        source = SOURCE.read_text()
        test(folder, "Token", source)
        check_reuse(folder, linked=args.linked)
        test(folder, "Fees", with_errors(source).replace("Account", "Holder")
             .replace("external transfer(", "external send("))
        test(folder, "Unissued", source.replace("creator.balance = initial", "creator.balance = 0"),
             rejection="expected the entire initial supply to be issued to msg.sender")
        test(folder, "ExtraMint", source.replace("    dst.balance = ?", "    dst.balance += amount\n"
                                                "    supply += amount"), rejection="transfer is outside the conserved account book profile")
        for package in args.package:
            with TemporaryDirectory() as target:
                check_delivery(Path(target), package.resolve(), folder / "Token.lean")
