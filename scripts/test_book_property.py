"""Check account issuance, optional packaged executions and their self-contained exports."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_source_book import SOURCE, ROOT, with_errors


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
    if f"def raw : List Nat := {list(path.read_bytes())}" not in proof or "import Hence.EVM." in proof:
        raise AssertionError("unbound or bytecode-dependent claim")
    print(f"Checked {name}", flush=True)


def check_delivery(folder, package):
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
    parser.add_argument("--package", action="append", type=Path, default=[],
                        help="also replay a Token.hence package built with --trust native")
    args = parser.parse_args()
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
        test(folder, "Fees", with_errors(source).replace("Account", "Holder")
             .replace("external transfer(", "external send("))
        test(folder, "Unissued", source.replace("creator.balance = initial", "creator.balance = 0"),
             rejection="expected the entire initial supply to be issued to msg.sender")
        test(folder, "ExtraMint", source.replace("    dst.balance = ?", "    dst.balance += amount\n"
                                                "    supply += amount"), rejection="transfer is outside the conserved account book profile")
        for package in args.package:
            with TemporaryDirectory() as target:
                check_delivery(Path(target), package.resolve())
