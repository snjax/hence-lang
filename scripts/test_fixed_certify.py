"""Exercise the one-pass CLI and its auditable outputs on two different clients."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]


def check(args, expected_error=None):
    proc = subprocess.run([sys.executable, "-B", ROOT / "scripts/fem.py", *args],
                          text=True, capture_output=True, cwd=ROOT)
    log = proc.stdout + proc.stderr
    if expected_error is None:
        assert proc.returncode == 0, log
    else:
        assert proc.returncode != 0 and expected_error in log, log


def exercise(folder, product):
    contract, expr, trust = ("Product", "x * y", "z3") if product else ("Deposits", "total", "native")
    client = folder / f"{contract}.lean"
    client.write_bytes((ROOT / "examples/fixed" / client.name).read_bytes())
    out = folder / "checked"
    args = ["--engine", "fixed", "--nondecreasing", expr, "--link-token", "--trust", trust]
    if product:
        args.extend(["--post", "sellX", "x*y <= result.x*result.y && result.x*result.y < x*y + result.x",
                     "--post", "sellY", "x*y <= result.x*result.y && result.x*result.y < x*y + result.y"])
    else:
        args.extend(["--post", "deposit", "result.total >= total && token == result.token"])
    start = monotonic()
    check(["certify", client, out, *args])
    print(f"certify {contract} in {monotonic() - start:.2f}s", flush=True)
    reports = {}
    names = ["Property", "TokenLink", "Post1"]
    if product:
        names.append("Post2")
    for name in names:
        proof = (out / f"{name}.lean").read_bytes()
        report = json.loads((out / f"{name}.lean.trust.json").read_bytes())
        assert report["policy"] == trust and report["sourceProofSHA256"] == sha256(proof).hexdigest()
        reports[name] = {f["provider"] for f in report["additional"]}
    assert reports["TokenLink"] == {"native_decide"}
    assert reports["Property"] == ({"native_decide", "z3"} if product else {"native_decide"})
    for name in names[2:]:
        assert reports[name] == reports["Property"]
        assert "Timed.Postcondition" in (out / f"{name}.lean").read_text()
    check(["verify", client, out / "package", "--engine", "fixed", "--trust", trust])
    # A different image in the last obligation must prevent publishing anything.
    wrong = folder / "changed.hex"
    wrong.write_text("00")
    fail = folder / "failed"
    check(["certify", client, fail, *args, "--runtime", wrong], "TokenLinkCertificate.lean")
    assert not fail.exists()
    # A false postcondition must prevent publication even without a measure.
    false = ["sellX", "x*y == result.x*result.y"] if product else ["deposit", "total == result.total"]
    check(["certify", client, fail, "--engine", "fixed", "--trust", trust, "--post", *false],
          "Post1Certificate.lean")
    assert not fail.exists()
    # No prior result becomes a cache entry for the same source path.
    snapshot = {p: p.read_bytes() for p in out.rglob("*") if p.is_file()}
    client.write_text("changed")
    check(["certify", client, out, *args], "output folder must be empty")
    assert snapshot == {p: p.read_bytes() for p in out.rglob("*") if p.is_file()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--product", action="store_true", help="use Product with Z3 instead of Deposits")
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), parser.parse_args().product)
