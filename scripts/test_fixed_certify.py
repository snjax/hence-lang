"""Exercise the one-pass CLI and its auditable outputs on two different clients."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import shutil
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import release

ROOT = Path(__file__).resolve().parents[1]


def check(args, expected_error=None):
    proc = subprocess.run([sys.executable, "-B", ROOT / "scripts/fem.py", *args],
                          text=True, capture_output=True, cwd=ROOT)
    log = proc.stdout + proc.stderr
    if expected_error is None:
        assert proc.returncode == 0, log
    else:
        assert proc.returncode != 0 and expected_error in log, log


def check_product_bundle(out):
    """Validate the same artifacts that will be sealed in a trusted release."""
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        copy = root / "Product"
        shutil.copytree(out, copy)
        record = release.product_record(root, ROOT)
        assert record["bounds"] == dict(release.PRODUCT_BOUNDS)
        assert record["facts"]["TokenLink"]["z3"] == 0
        proof = copy / "Post2.lean"
        report = copy / "Post2.lean.trust.json"
        original = json.loads(report.read_bytes())

        def reject(expected):
            try:
                release.product_record(root, ROOT)
            except ValueError as error:
                assert expected in str(error), error
            else:
                raise AssertionError(f"accepted an invalid Product bundle: {expected}")

        assert record["sends"] == dict(release.PRODUCT_SENDS)
        assert record["facts"]["Sends1"] == record["facts"]["Sends2"]
        path = copy / "Sends1.lean"
        audit = copy / "Sends1.lean.trust.json"
        trace, trusted = path.read_bytes(), audit.read_bytes()
        changed = trace.replace(b"coinY.transfer(msg.sender,", b"coinY.transfer(msg.self,", 1)
        assert changed != trace
        path.write_bytes(changed)
        audit.write_text(json.dumps(dict(json.loads(trusted), sourceProofSHA256=sha256(changed).hexdigest())))
        reject("Wrong Product outgoing calls")
        for weaker in (trace.replace(b"Timed.TokenOutgoing ", b"Timed.Outgoing ", 1),
                       trace.replace(b"tokenImage = Token.code", b"True", 1)):
            assert weaker != trace
            path.write_bytes(weaker)
            audit.write_text(json.dumps(dict(json.loads(trusted), sourceProofSHA256=sha256(weaker).hexdigest())))
            reject("Missing Product ordered token effects")
        path.write_bytes(trace)
        audit.write_bytes(trusted)
        # A well-formed v7 reserve bound omits the link to the current call.
        # Updating the file digest must not silently weaken a v8 check.
        full = proof.read_bytes()
        partial = full.replace(release.PRODUCT_BOUNDS[1][1].encode(), release.PRODUCT_BOUNDS_V7[1][1].encode())
        assert partial != full
        proof.write_bytes(partial)
        report.write_text(json.dumps(dict(original, sourceProofSHA256=sha256(partial).hexdigest())))
        reject("Wrong Product method or rounding bound")
        proof.write_bytes(full)
        report.write_text(json.dumps(original))
        changed = json.loads(report.read_bytes())
        next(row for row in changed["additional"] if row["provider"] == "z3")["result"] = "unknown"
        report.write_text(json.dumps(changed))
        reject("Missing Product solver evidence")
        # Replacing both a proof and its matching report preserves local hashes.
        # The exporter must still demand a bound on the other direction.
        proof.write_bytes((copy / "Post1.lean").read_bytes())
        report.write_text(json.dumps(original))
        reject("Changed Product Post2 proof")
        report.write_bytes((copy / "Post1.lean.trust.json").read_bytes())
        reject("Wrong Product method or rounding bound")


def exercise(folder, product):
    contract, expr, trust = ("Product", "x*y", "z3") if product else ("Deposits", "total", "native")
    client = folder / f"{contract}.lean"
    client.write_bytes((ROOT / "examples/fixed" / client.name).read_bytes())
    out = folder / "checked"
    args = ["--engine", "fixed", "--nondecreasing", expr, "--link-token", "--trust", trust]
    if product:
        for name, bound in release.PRODUCT_BOUNDS:
            args.extend(["--post", name, bound])
        args.extend(["--expected-calls", "100"])
        for name, expr in release.PRODUCT_SENDS:
            args.extend(["--sends", name, expr])
    else:
        args.extend(["--post", "deposit", "result.total == total + args.amount && token == result.token"])
        args.extend(["--sends", "deposit", "token.transferFrom(msg.sender, msg.self, args.amount)"])
    start = monotonic()
    check(["certify", client, out, *args])
    print(f"certify {contract} in {monotonic() - start:.2f}s", flush=True)
    if product:
        check_product_bundle(out)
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
    if not product:
        proof = (out / "Sends1.lean").read_bytes()
        report = json.loads((out / "Sends1.lean.trust.json").read_bytes())
        assert b"Timed.Outgoing" in proof and b"Timed.TokenOutgoing" in proof
        assert report["sourceProofSHA256"] == sha256(proof).hexdigest()
    check(["verify", client, out / "package", "--engine", "fixed", "--trust", trust])
    # Either linked statement must prevent publishing with different peer code.
    wrong = folder / "changed.hex"
    wrong.write_text("00")
    fail = folder / "failed"
    check(["certify", client, fail, *args, "--runtime", wrong], "tokenImage = Token.code")
    assert not fail.exists()
    # A false postcondition must prevent publication even without a measure.
    false = ["sellX", "x*y == result.x*result.y"] if product else ["deposit", "total == result.total"]
    check(["certify", client, fail, "--engine", "fixed", "--trust", trust, "--post", *false],
          "Post1Certificate.lean")
    assert not fail.exists()
    if not product:
        check(["certify", client, fail, "--engine", "fixed", "--trust", trust, "--sends", "deposit",
               "token.transferFrom(msg.sender, msg.sender, args.amount)"], "Sends1Certificate.lean")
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
