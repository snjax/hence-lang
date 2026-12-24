"""Check that a verified ABI-compatible token must also implement balance transfers."""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import hence_alpha as hence
import fixed_views as views

BASE = views.fixed.ROOT / "examples/fixed"
TOKEN = BASE / "Token.lean"
CREDITS = views.fixed.ROOT / "tests/FixedCredits.lean"


def swapped_actions():
    # Keep the exact declarations, invariant and method order in the bad case.
    # Both operations take (address,uint256) and return a bool acknowledgment.
    original = TOKEN.read_text()
    first, transfer, approve, delegated = original.split("  external ")
    pay, _, pay_body = transfer.partition("\n")
    grant, _, grant_body = approve.partition("\n")
    assert pay.startswith("transfer(dst") and grant.startswith("approve(spender")
    return "  external ".join([first, pay + "\n" + grant_body.replace("spender", "dst"),
                               grant + "\n" + pay_body.replace("dst", "spender"), delegated])


def cli(*args):
    with patch.object(sys, "argv", list(map(str, ["hence.py", *args]))):
        hence.main()


def build(root, source, token, *, reordered):
    package = root / "package"
    cli("build", source, package, "--engine", "fixed", "--trust", "native")
    report = json.loads((package / "trust.json").read_text())
    assert report["policy"] == "native" and report["theorem"] == "Hence.Request.delivered"
    assert "Batch.PairHistory.Total " in (package / "Expected.lean").read_text()
    actual, original = (json.loads((p / "abi.json").read_text()) for p in (package, token))
    assert (actual != original) == reordered
    assert sorted(actual, key=str) == sorted(original, key=str)
    assert (package / "runtime.hex").read_bytes() != (token / "runtime.hex").read_bytes()
    print("Standalone token verified with the same ABI", flush=True)
    return source, package


def link(pool, token, source, package, out):
    cli("link-roles", BASE / "SharePool.lean", pool,
        "--peer", "coinX", TOKEN, token, "--peer", "coinY", source, package,
        "--flow-rules", BASE / "SharePool.rules", "--trust", "native", "--out", out)


def check_rejected(args, root, provider):
    out = root / "Linked.lean"
    try:
        link(args.pool, args.token, *provider, out)
    except SystemExit as exc:
        errors = re.findall(r"Certificate\.lean:\d+:\d+: error: (.*)", str(exc))
        if errors != ["could not verify token balances for Provider2DSL.Token"]:
            raise
    else:
        raise AssertionError("linked a token that grants an allowance instead of transferring balances")
    assert not out.exists() and not out.with_name(out.name + ".trust.json").exists()
    print("Lean rejected the changed token behavior during role linking", flush=True)


def check_total(package):
    # Replay the same deployed bytes against a false total. The two scalar
    # fields have the same type, but only issued tracks the initial credit.
    program = CREDITS.read_text().replace("sumsTo s.holdings s.issued", "sumsTo s.holdings s.precision")
    boot, code = (views._image(package, key) for key in ("creation", "runtime"))
    files = {name: (package / name).read_text()
             for name in ("creation.hex", "runtime.hex", "abi.json", "Certificate.lean")}
    files["Expected.lean"], files["Request.lean"] = views.obligations(
        views._prelude(CREDITS.stem, program), CREDITS.stem, boot, code,
        allow_constructor_suffix=views._suffix_hint(boot))
    try:
        views.replay(files, "native")
    except SystemExit as exc:
        errors = re.findall(r"(\w+\.lean):(\d+):\d+: error: (.*)", str(exc))
        lines = files["Certificate.lean"].splitlines()
        if not errors or any(module != "Certificate.lean" or "omega could not prove" not in reason
                             or not lines[int(n)-1].strip().startswith("finish ")
                             for module, n, reason in errors):
            raise
    else:
        raise AssertionError("verified a fixed total unrelated to the initial credit")
    print("Lean rejected the wrong total in the constructor proof", flush=True)


def check_physical():
    # Repeat the linker's physical witness without replaying the three images.
    # At address 17 this layout writes slot 19, the original Token writes 18.
    lean = "import Hence.IR.Auto.Batch.PairNet\n" + views.prelude(CREDITS) + """
namespace Hence.FixedRequest
open EVM IR.Auto.Batch IR.Auto.FrameProof
example (a : FixedCredits.State) (s : Storage.State) (h : Fits slots a s) :
    s.current 19 = a.holdings 17 := by
  fail_if_success have wrong : Asset.Physical accountBase slots 1 :=
    Asset.physical (fields := scalarSlots) (fun _ => rfl)
  have actual : Asset.Physical accountBase slots 2 :=
    Asset.physical (fields := scalarSlots) (fun _ => rfl)
  fail_if_success have wrong : s.current 18 = a.holdings 17 := actual a s h 17 (by decide)
  exact actual a s h 17 (by decide)
end Hence.FixedRequest
"""
    views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=lean)
    print("Lean rejected the old balance base and verified the shifted slot", flush=True)


def check_delivery(out):
    statement = out.read_text().split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert statement.count("Batch.PairHistory.Flow ") == 5
    assert statement.count("Batch.Asset.History ") == 5
    assert statement.count("Batch.Asset.MixedHistory ") == 5
    assert statement.count("(provider1 rd1 wr1) (provider2 rd2 wr2)") == 4
    assert statement.count("(provider2 rd2 wr2) (provider1 rd1 wr1)") == 1
    for i, name in enumerate((TOKEN.stem, CREDITS.stem), 1):
        v = f"Provider{i}"
        ns = f"_root_.{v}DSL.{name}"
        inputs = f"{v}.accountBase {ns}.methods"
        base = f"({v}.scalarSlots ({{}} : {ns}.State)).length"
        guarded = "false" if f"Batch.PairHistory.FromActivation init{i} " in statement else "true"
        assert f"Batch.Asset.Physical {v}.accountBase {v}.slots {base}" in statement
        assert (f"Batch.Asset.Matches {v}.accountBase {guarded} image{i} {v}.slots "
                f"{v}.pairBase r{i} {v}.events {ns}.methods gs{i} rd{i} wr{i} ") in statement
        assert f"Batch.Asset.Standard {inputs}" in statement
        assert f"Batch.Asset.MixedComplete (mixedProvider{i} rd{i} wr{i} {v}.condition)" in statement
        assert f"Batch.Asset.Settles {inputs} {v}.slots {v}.pairBase {v}.events" in statement
    receipt = json.loads(out.with_name(out.name + ".trust.json").read_text())
    assert receipt["policy"] == "native" and receipt["theorem"] == "Hence.Request.delivered"
    print("Linked tokens with different layouts and method orders", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pool", type=Path, required=True, help="verified SharePool package")
    parser.add_argument("--token", type=Path, required=True, help="verified Token package")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / TOKEN.name
        source.write_text(swapped_actions())
        check_rejected(args, root, build(root, source, args.token, reordered=False))
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source, package = build(root, CREDITS, args.token, reordered=True)
        for base, path in enumerate((args.token, package), 1):
            assert f"credit := some ({base}, .arg 0)" in (path / "Certificate.lean").read_text()
        check_physical()
        check_total(package)
        out = root / "Linked.lean"
        link(args.pool, args.token, source, package, out)
        check_delivery(out)


if __name__ == "__main__":
    main()
