"""Mutation tests for a freshly replayed LiquidityMarket directory."""
import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import liquidity_bundle as bundle
from release import ROOT, TOKEN_IMAGES, sha


def exercise(folder):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / "source"
        shutil.copytree(folder, root / bundle.NAME)
        expected = bundle.record(root, ROOT)
        assert json.loads(json.dumps(expected)) == expected
        assert len(expected["files"]) == 10
        assert set(expected["roles"]) == {"coinX", "coinY", "shares"}
        assert len(expected["distinct"]) == 3
        assert [x["method"] for x in expected["products"]] == ["sellX", "sellY"]
        assert [x["rounding"] for x in expected["liquidity"]] == ["ceiling", "floor"]
        assert list(expected["frameGas"]) == [*bundle.READS, *bundle.MOVES]
        assert expected["facts"]["native_decide"] == expected["clientFacts"]["native_decide"] + 11
        for name, digest in expected["sources"].items():
            dest = source / name
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / name, dest)
            assert sha(dest.read_bytes()) == digest
        assert bundle.record(root, source) == expected
        package = root / bundle.CLIENT
        proof = root / bundle.PROOF
        report = root / bundle.REPORT

        count = 0

        def reject(changes):
            nonlocal count
            # Even a matching hash of a weakened statement must be rejected.
            if proof in changes and report not in changes:
                trust = json.loads(report.read_bytes())
                trust["sourceProofSHA256"] = sha(changes[proof])
                changes[report] = (json.dumps(trust, sort_keys=True, indent=2) + "\n").encode()
            original = {p: p.read_bytes() if p.exists() else None for p in changes}
            try:
                for p, data in changes.items():
                    assert data != original[p], p
                    if data is None:
                        p.unlink()
                    else:
                        p.write_bytes(data)
                try:
                    bundle.record(root, source)
                except ValueError:
                    count += 1
                else:
                    raise AssertionError(f"Accepted mutation of {list(changes)}")
            finally:
                for p, data in original.items():
                    if data is None:
                        p.unlink()
                    else:
                        p.write_bytes(data)

        def change(path, old, new):
            reject({path: path.read_text().replace(old, new, 1).encode()})

        for old, new in (
            ('"addLiquidity" .add', '"addLiquidity" .remove'),
            ('"removeLiquidity" .remove', '"removeLiquidity" .add'),
            ("Timed.LiquidityHistory", "True ∨ Timed.LiquidityHistory"),
            ("State.supply ∧", "State.coinX ∧"),
            ("Timed.ProductHistory", "False ∨ Timed.ProductHistory"),
            ("State.coinX 997 1000 ∧", "State.coinX 990 1000 ∧"),
            ("Timed.TokenThread", "Timed.TokenHistory"),
            ("Timed.DialogueHistory", "Timed.TokenHistory"),
            ("Timed.DeployedApart", "True ∨ Timed.DeployedApart"),
            ("Timed.TotalWithChecks", "Timed.TotalWithPeers"),
            ("Remote.pins world ns images = true", "True"),
            ("Timed.Calls.TokenAnswers s.shares role2", "Timed.Calls.TokenAnswers s.shares role1"),
            ("TokenPeer.Effects role2", "TokenPeer.Effects role0"),
            ("Timed.Calls.readRows", "Timed.Calls.moveRows"),
            ("Timed.Calls.moveCosts", "Timed.Calls.readGroupCosts"),
            ("quoteX(uint256)", "quoteY(uint256)"),
            ("seed(uint256,uint256)", "seed(uint256)"),
            ("theorem delivered : RoleDelivery", "theorem delivered : True"),
            ("import FormalEVM.IR.Auto.Remote.Sequence.RoundUp\n", ""),
            ("namespace FormalEVM.RoleLink", "import Expected\nnamespace FormalEVM.RoleLink"),
        ):
            change(proof, old, new)
        for signatures in (bundle.READS, bundle.MOVES):
            costs = [expected["frameGas"][signature] for signature in signatures]
            for i in range(len(costs)):
                changed = costs.copy()
                changed[i] += 1
                change(proof, f"= some {costs}", f"= some {changed}")
        change(package / "Request.lean", "delivered : Delivery", "delivered : True")
        change(package / "Expected.lean", "Timed.TotalWithPeers", "True ∨ Timed.TotalWithPeers")
        change(package / "Certificate.lean", "sendIds : List Nat := [1,", "sendIds : List Nat := [0,")
        change(package / "assumptions.json", '"temp17"', '"temp9"')
        change(package / "abi.json", '"nonpayable"', '"payable"')
        change(package / "trust.json", '"native_decide"', '"cvc5"')
        change(report, '"native"', '"strict"')
        change(report, "RoleLink.serves2", "RoleLink.serves3")
        change(report, "RoleLink.effects1", "RoleLink.effects2")
        change(report, "Request.role1 = true", "Request.role2 = true")
        change(report, "moveCosts", "readGroupCosts")
        change(report, "totalSupply", "balanceOf")
        change(report, "sourceProofSHA256", "missing")
        reject({package / "unexpected": b"unexpected"})
        reject({package / "Request.lean": None})
        change(source / bundle.SOURCE, "checkedMin", "checkedMax")
        change(source / bundle.RULES, "liquidity add", "liquidity remove")
        for image in (package / "creation.hex", package / "runtime.hex", *(source / s for s in TOKEN_IMAGES)):
            raw = image.read_bytes()
            reject({image: raw[:-3] + (b"00" if raw[-3:-1] != b"00" else b"01") + b"\n"})
        dependency = source / "FormalEVM/IR/Auto/Batch/FramePlan.lean"
        reject({dependency: None})
        dependency.write_bytes(dependency.read_bytes() + b"\n")
        assert bundle.record(root, source)["sources"] != expected["sources"]
        print(f"LiquidityMarket bundle OK, {len(expected['sources'])} inputs, {count} mutations rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="Directory containing package and RoleLink.lean")
    exercise(parser.parse_args().folder)
