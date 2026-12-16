"""Check that a verified ABI-compatible token must also implement balance transfers."""
import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fem
import fixed_views as views

BASE = views.fixed.ROOT / "examples/fixed"
TOKEN = BASE / "Token.lean"


def variants():
    # Keep the exact declarations, invariant and method order in the bad case.
    # Both operations take (address,uint256) and return a bool acknowledgment.
    original = TOKEN.read_text()
    first, transfer, approve, delegated = original.split("  external ")
    pay, _, pay_body = transfer.partition("\n")
    grant, _, grant_body = approve.partition("\n")
    assert pay.startswith("transfer(dst") and grant.startswith("approve(spender")
    wrong = "  external ".join([first, pay + "\n" + grant_body.replace("spender", "dst"),
                                grant + "\n" + pay_body.replace("dst", "spender"), delegated])

    # Change the indices of balanceOf, transfer and transferFrom independently
    # of the balance projection's name. No role should depend on these indices.
    head, total, balance, allowance = first.split("  view ")
    first = "  view ".join([head, balance, total, allowance])
    right = "  external ".join([first, delegated.removesuffix("}\n") + "\n", approve,
                                transfer.rstrip() + "\n}\n"]).replace("balances", "holdings")
    return wrong, right


def cli(*args):
    with patch.object(sys, "argv", list(map(str, ["fem.py", *args]))):
        fem.main()


def build(root, program, token, *, reordered):
    source, package = root / "Token.lean", root / "package"
    source.write_text(program)
    cli("build", source, package, "--engine", "fixed", "--trust", "native")
    report = json.loads((package / "trust.json").read_text())
    assert report["policy"] == "native" and report["theorem"] == "FormalEVM.Request.delivered"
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


def check_accepted(args, root, provider):
    out = root / "Linked.lean"
    link(args.pool, args.token, *provider, out)
    statement = out.read_text().split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert statement.count("Batch.PairHistory.Flow ") == 5
    for i in (1, 2):
        v = f"Provider{i}"
        inputs = f"{v}.accountBase _root_.{v}DSL.Token.methods"
        assert f"Batch.Asset.Standard {inputs}" in statement
        assert f"Batch.Asset.Settles {inputs} {v}.slots {v}.pairBase {v}.events" in statement
    receipt = json.loads(out.with_name(out.name + ".trust.json").read_text())
    assert receipt["policy"] == "native" and receipt["theorem"] == "FormalEVM.Request.delivered"
    print("Linked a token with renamed balances and reordered methods", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pool", type=Path, required=True, help="verified SharePool package")
    parser.add_argument("--token", type=Path, required=True, help="verified Token package")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    wrong, right = variants()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        check_rejected(args, root, build(root, wrong, args.token, reordered=False))
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        check_accepted(args, root, build(root, right, args.token, reordered=True))


if __name__ == "__main__":
    main()
