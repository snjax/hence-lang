"""Exercise the one-pass CLI and its auditable outputs on different clients."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import shutil
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import release

ROOT = Path(__file__).resolve().parents[1]


def check(args, expected_error=None):
    proc = subprocess.run([sys.executable, "-B", ROOT / "scripts/hence_alpha.py", *args],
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


def fee_quotes(folder):
    """Change the DSL formula, then check the exact quotation on the new image."""
    from test_fixed_product import fee_variant
    client = fee_variant(folder)
    out = folder / "fees"
    flags = ["--engine", "fixed", "--trust", "z3"]
    args = ["certify", client, out, *flags, "--link-token", "--expected-calls", "100",
            "--nondecreasing", "x*y"]
    claims = []
    for a, b in (("x", "y"), ("y", "x")):
        price = f"args.d{a} * 997 * {b} / ({a} * 1000 + args.d{a} * 997)"
        claim = (f"{a} + args.d{a} == result.{a} && {b} - result.{b} == {price} && "
                 f"args.min{b.upper()} <= {b} - result.{b}")
        claims.append(claim)
        args.extend(["--post", "sell" + a.upper(), claim])
    check(args)
    for i, claim in enumerate(claims, 1):
        proof = (out / f"Post{i}.lean").read_bytes()
        assert claim.encode() in proof and b"Timed.Postcondition" in proof
        report = json.loads((out / f"Post{i}.lean.trust.json").read_bytes())
        assert report["sourceProofSHA256"] == sha256(proof).hexdigest()
        assert {row["provider"] for row in report["additional"]} == {"z3", "native_decide"}
    assert "Timed.BoundTokenEffects" in (out / "TokenLink.lean").read_text()
    print("Both fee quotes, reserve product and ordered payments checked", flush=True)
    if os.environ.get("FIXED_ANVIL") == "1":
        from allowance_fixture import chain
        from test_fixed_product import exercise as live
        with chain.anvil() as rpc:
            live(rpc, out / "package", True)
    # A one-unit change in the fee must not certify against this DSL.
    wrong = folder / "IncorrectFee.lean"
    check(["prove", client, *flags, "--post", "sellX", claims[0].replace("997", "998"),
           "--out", wrong], "did not establish unsat")
    assert not wrong.exists() and not wrong.with_suffix(".lean.trust.json").exists()
    print("Rejected altered fee", flush=True)


def token_roles(folder, client):
    """Link both assets and prove a product rule per direction in one compile."""
    out, fail = folder / "roles", folder / "failed"
    args = ["--engine", "fixed", "--trust", "native", "--funded",
            "--token", "coinX", "--token", "coinY", "--distinct", "coinX", "coinY",
            "--product", "sellX", "coinX", "coinY", "997", "1000",
            "--product", "sellY", "coinY", "coinX", "997", "1000"]
    if client.stem == "QuotedMarket":
        args[:0] = ["--expected-calls", "100"]
    check(["certify", client, out, *args])
    assert {p.name for p in out.iterdir()} == {"package", "RoleLink.lean", "RoleLink.lean.trust.json"}
    proof = (out / "RoleLink.lean").read_bytes()
    report = json.loads((out / "RoleLink.lean.trust.json").read_bytes())
    assert report["policy"] == "native" and report["sourceProofSHA256"] == sha256(proof).hexdigest()
    assert {f["provider"] for f in report["additional"]} == {"native_decide"}
    assert {f["name"].split(".")[1] for f in report["additional"]} == {"FixedRequest", "RoleLink"}
    package = out / "package"
    base = (package / "Certificate.lean").read_bytes().removeprefix(b"import Expected\n")
    assert proof.count(base) == 1 and b"ClientDSL" not in proof
    statement = proof.decode().split("def RoleDelivery : Prop :=", 1)[1].split("#eval", 1)[0]
    boot, code = (list(bytes.fromhex((package / f"{k}.hex").read_text())) for k in ("creation", "runtime"))
    assert statement.count(f"Timed.ProductHistory {boot} {code} pc ") == 2
    assert f"Timed.DeployedApart {boot} {code} pc " in statement
    assert "Timed.DialogueHistory" in statement and f"funded {code} rc ic" in statement
    for x, y in (("X", "Y"), ("Y", "X")):
        state = f"_root_.{client.stem}.State"
        assert f'"sell{x}" {state}.coin{x} {state}.coin{y} 997 1000' in statement
    assert b"theorem delivered : RoleDelivery := RoleLink.verified" in proof
    if client.stem == "QuotedMarket" and os.getenv("FIXED_ANVIL") == "1":
        from allowance_fixture import chain
        from test_quoted_market_evm import exercise
        with chain.anvil() as rpc:
            exercise(rpc, package)
    print("Both asset roles, distinct deployment, history, product rules and gas certified", flush=True)
    # The base and first product are valid. Rejection of the second product
    # must leave neither an incomplete package nor a partial trust report.
    check(["certify", client, fail, *args[:-2], "998", "1000"],
          "could not verify --product sellY coinY coinX 998 1000")
    assert not fail.exists() and set(folder.iterdir()) == {out}
    print("Rejected the second fee without publishing any files", flush=True)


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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--fee", action="store_true", help="check exact fee quotes in both directions")
    mode.add_argument("--product", action="store_true", help="use Product with Z3 instead of Deposits")
    mode.add_argument("--roles", type=Path, nargs="?", const=ROOT / "examples/fixed/DistinctMarket.lean",
                      help="check the combined token roles and fee rules on a market")
    with TemporaryDirectory() as tmp:
        args = parser.parse_args()
        if args.fee:
            fee_quotes(Path(tmp))
        elif args.roles:
            token_roles(Path(tmp), args.roles.resolve())
        else:
            exercise(Path(tmp), args.product)
