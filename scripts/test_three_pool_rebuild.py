"""Change the ThreePool DSL and replay the linked proofs for the edited package.

Run python3 scripts/test_three_pool_rebuild.py --rename --reverse --extend --native-images --recheck
to also replay the exported 40-method package and reject the old pair of images.
Use --write-only to exercise the compiler without the full Lean replay.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from pool_workspace import ROOT, SOURCE, stage

CODE = Path("Hence/ThreePool/Code.lean")
# Keccak-256 of NAME(address,uint256[3],uint256[3],uint256,uint256).
OLD_TOPIC = bytes.fromhex("423f6495a08fc652425cf4ed0d1f9e37e571d9b9529b1c1c23cce780b2e7df0d")
NEW_TOPIC = bytes.fromhex("6e06e14d8b28c7c96fa15c545ccbb432e97d65e179ab15f57a6a7efdc615254d")
# Four-byte selectors for NAME(uint256[3],uint256).
OLD_TAG, NEW_TAG = bytes.fromhex("4515cef3"), bytes.fromhex("9b021c32")


# Signatures in the optional extension (two new selectors and the event topic).
EXTRA = {
    "kill_deadline": bytes.fromhex("2a426896"),
    "postpone_fee": bytes.fromhex("1d278440"),
    "FeePostponed": bytes.fromhex("27eb9732837005668da19b9c08521eb18df33457650351c804b7d356507635cf"),
}


def mutate(root, rename, reorder=False, extend=False):
    def replace(name, old, new):
        path = root / SOURCE / name
        text = path.read_text()
        if text.count(old) != 1:
            raise AssertionError(f"expected one {old!r} in {name}")
        path.write_text(text.replace(old, new))

    replace("ThreePool.hence", "fee * 3 / 8", "fee * 301 / 800")
    replace("Public.hence", "event AddLiquidity(", "event Contributed(")
    replace("Public.hence", "emit AddLiquidity(", "emit Contributed(")
    if rename:
        replace("Public.hence", "external add_liquidity(", "external contribute(")
    if extend:
        replace("Public.hence", "  event StopRampA(UInt, UInt)",
                "  event StopRampA(UInt, UInt)\n  event FeePostponed(indexed UInt, UInt)")
        replace("Public.hence", "  external apply_new_fee(", """  external postpone_fee(delay: UInt) {
    require msg.sender == owner && feeDeadline > 0 && delay > 0
    let deadline = feeDeadline + delay
    feeDeadline = deadline
    emit FeePostponed(deadline, delay)
  }

  external apply_new_fee(""")
        replace("Public.hence", "\n}", "\n\n  external view kill_deadline() = killDeadline\n}")
    if reorder or extend:
        # Track ABI order independently of the source compiler.
        public = root / SOURCE / "Public.hence"
        body, end = public.read_text().rsplit("\n}", 1)
        rows = list(re.finditer(r"(?m)^  external (?:view )?(\w+)\(", body))
        order = [row[1] for row in rows]
        assert len(order) == (40 if extend else 38)
        if reorder:
            bounds = [r.start() for r in rows] + [len(body)]
            parts = [body[a:b].rstrip() for a, b in zip(bounds, bounds[1:])]
            public.write_text(body[:bounds[0]] + "\n\n".join(reversed(parts)) + "\n}" + end)
            order.reverse()
        return order
    return None


def literal(text, name):
    chunks = re.findall(rf"private def {name}_\d+ : EVM.Bytes := (\[[^]]*\])", text)
    if not chunks:
        raise AssertionError(f"missing literal {name}")
    return b"".join(bytes(json.loads(chunk)) for chunk in chunks)


def images(root):
    """Read generator literals before and after --write, without rebuilding the baseline."""
    text = (root / CODE).read_text()
    code = literal(text, "bytes")
    init = re.search(r"def init : EVM.Bytes := (\[[^]]*\]) \+\+ code", text)
    if not init:
        raise AssertionError("missing constructor prefix")
    return {"runtime.hex": code, "creation.hex": bytes(json.loads(init[1])) + code}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_change(before, after, rename, extend=False):
    for name, data in after.items():
        old = before[name]
        print(f"{name} {len(old)} {digest(old)} -> {len(data)} {digest(data)}", flush=True)
        assert len(data) != len(old) and digest(data) != digest(old), name
    old, new = before["runtime.hex"], after["runtime.hex"]
    assert OLD_TOPIC in old and NEW_TOPIC not in old
    assert NEW_TOPIC in new and OLD_TOPIC not in new
    assert OLD_TAG in old and NEW_TAG not in old
    assert (NEW_TAG in new) == rename and (OLD_TAG in new) != rename
    for name, value in EXTRA.items():
        assert value not in old and (value in new) == extend, name
    # PUSH2 301 and PUSH2 800, both wider than the original PUSH1 operands.
    for n in (301, 800):
        push = b"\x61" + n.to_bytes(2, "big")
        assert new.count(push) > old.count(push)


def check_linked_trust(proof, native_images):
    report = json.loads(proof.with_suffix(".lean.trust.json").read_text())
    assert report["theorem"] == "Hence.Request.delivered" and report["policy"] == "native"
    assert report["sourceProofSHA256"] == digest(proof.read_bytes())
    check_linked_claims(report, native_images)


def check_linked_claims(report, native_images):
    expected = {
        "decide (Hence.World.Execution.Tail.Graph.all Hence.World.Execution.Tail.Graph.plain "
        "Hence.ThreePool.code (Hence.IR.FixedEntry.sites Hence.ThreePool.rows) = true) = true",
        "decide (Hence.IR.Auto.FrameProof.Remote.networkChecks Hence.ThreePool.code "
        "Hence.ThreePool.roles "
        "[Hence.CurveLP.code, Hence.Token.code, Hence.Token.code, Hence.Token.code] "
        "= true) = true"
    }
    if native_images:
        for image, target in (("boot", "ThreePool.init"), ("body", "ThreePool.code"),
                              ("lpImage", "CurveLP.code"), ("coinImage", "Token.code")):
            expected.add(f"decide (Hence.Request.{image} = Hence.{target}) = true")
    extra = report["additional"]
    assert [a["provider"] for a in extra] == ["native_decide"] * len(expected)
    claims = {" ".join(a["claim"].split()) for a in extra}
    assert claims == expected, claims ^ expected


def check_transfer_indices(root, methods, rename):
    """The budget checker must follow the new declaration order and selector."""
    import lake_build
    query = """import Hence.ThreePool.Linked
import Hence.IR.Auto.Batch.MoveBudgets
open Hence.IR.Auto.Batch.Timed.Calls
#eval IO.println (Lean.toJson (MoveForecast.indices Hence.DSL.ThreePool.methods Hence.ThreePool.groups)).compress
"""
    result = lake_build.run(root, "env", "lean", "--trust=0", "--stdin",
                            input=query, text=True, capture_output=True, check=True)
    rows = json.loads(result.stdout.splitlines()[-1])
    transfers = {"contribute" if rename else "add_liquidity", "exchange", "remove_liquidity",
                 "remove_liquidity_one_coin", "remove_liquidity_imbalance", "withdraw_admin_fees"}
    assert rows == sorted(methods.index(name) for name in transfers), rows


def check_export(root, package, proof, after, rename, order=None, *, native_images=False):
    for name, data in after.items():
        assert (package / name).read_bytes() == b"0x" + data.hex().encode() + b"\n", name
    for name in ("ThreePool.hence", "Public.hence", "State.lean", "Contract.lean"):
        assert (package / name).read_bytes() == (root / SOURCE / name).read_bytes(), name
    abi = json.loads((package / "abi.json").read_text())
    events = [row["name"] for row in abi if row["type"] == "event"]
    methods = [row["name"] for row in abi if row["type"] == "function"]
    if order is not None and "postpone_fee" in order:
        assert len(methods) == 40 and len(events) == 12
        entries = {row["name"]: row for row in abi if "name" in row}
        getter = entries["kill_deadline"]
        assert getter["stateMutability"] == "view" and getter["inputs"] == []
        assert [r["type"] for r in getter["outputs"]] == ["uint256"]
        change = entries["postpone_fee"]
        assert change["stateMutability"] == "nonpayable" and change["outputs"] == []
        assert [r["type"] for r in change["inputs"]] == ["uint256"]
        event = entries["FeePostponed"]
        assert event["type"] == "event" and not event["anonymous"]
        assert [(r["type"], r["indexed"]) for r in event["inputs"]] == [("uint256", True), ("uint256", False)]
    if order is not None:
        assert methods == order, "ABI lost the new declaration order"
    assert events.count("Contributed") == 1 and "AddLiquidity" not in events
    assert methods.count("contribute") == int(rename)
    assert methods.count("add_liquidity") == int(not rename)
    check_transfer_indices(root, methods, rename)
    text = proof.read_text()
    assert "theorem delivered : Required" in text and "ThreePool.Linked boot body lpImage coinImage" in text
    for side in ("Move", "Read"):
        assert f"IR.Auto.Batch.Timed.Calls.{side}Forecast.Supported body Ready storage DSL.ThreePool.methods groups" in text
    prefix = re.search(r"def boot : EVM.Bytes := (\[[^]]*\]) \+\+ body", text)
    boot = bytes(json.loads(prefix[1])) + literal(text, "body") if prefix else literal(text, "boot")
    assert boot == after["creation.hex"]
    assert literal(text, "body") == after["runtime.hex"]
    for role, name in (("lpImage", "curve_lp"), ("coinImage", "token")):
        image = (root / f"backend/{name}.runtime.hex").read_text().strip()
        assert literal(text, role) == bytes.fromhex(image.removeprefix("0x"))
    check_linked_trust(proof, native_images)
    print("Verified the modified ABI, exact exported images and linked proof with native trust report.")


def recheck(root, package, proof, before, env, *, native_images):
    """Check the delivery in a fresh process without regenerating the client."""
    cmd = [sys.executable, "-Bu", "scripts/verify_three_pool.py", SOURCE]
    options = ["--native-images"] if native_images else []
    replay = root / "Rechecked.lean"
    shipped = {p.name: p.read_bytes() for p in package.iterdir()}
    subprocess.run([*cmd, package, "--link-peers", replay, *options], cwd=root, env=env, check=True)
    assert {p.name: p.read_bytes() for p in package.iterdir()} == shipped
    assert replay.read_bytes() == proof.read_bytes()
    check_linked_trust(replay, native_images)

    # Keep the new DSL, ABI and peers. The old creation code still deploys
    # its own runtime, so the image binding itself must catch the mismatch.
    stale = root / "Stale"
    shutil.copytree(package, stale)
    for name, data in before.items():
        (stale / name).write_bytes(b"0x" + data.hex().encode() + b"\n")
    out = root / "Rejected.lean"
    result = subprocess.run([*cmd, stale, "--link-peers", out, *options], env=env, cwd=root,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    marker = "Tactic `native_decide` evaluated" if native_images else "Tactic `decide` proved"
    assert result.returncode == 1 and marker in result.stdout, result.stdout
    assert "boot = ThreePool.init" in result.stdout, result.stdout
    assert not out.exists() and not out.with_suffix(".lean.trust.json").exists()
    print("Replayed the exported package and rejected the original image pair in Lean.")
    print("Certificate SHA256", digest(proof.read_bytes()))


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rename", action="store_true", help="also change the public method to contribute")
    parser.add_argument("--reverse", action="store_true", help="reverse the DSL method declarations")
    parser.add_argument("--extend", action="store_true", help="add a getter, an action and an event")
    parser.add_argument("--write-only", action="store_true", help="skip export and linked proof replay")
    parser.add_argument("--recheck", action="store_true", help="replay the exported package and reject stale images")
    parser.add_argument("--native-images", action="store_true", help="use and audit native image equality checks")
    args = parser.parse_args()
    if (args.native_images or args.recheck) and args.write_only:
        parser.error("--native-images and --recheck require a linked proof")
    # A sibling directory allows reflinks even when /tmp is on another filesystem.
    with TemporaryDirectory(prefix="three-pool-rebuild-", dir=ROOT.parent) as tmp:
        root = Path(tmp)
        stage(root)
        before = images(root)
        order = mutate(root, args.rename, args.reverse, args.extend)
        env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

        def run(*command):
            subprocess.run([sys.executable, "-Bu", *command], env=env, cwd=root, check=True)

        if args.write_only:
            run("backend/three_pool.py", "--write")
        else:
            package, proof = root / "Pool", root / "Linked.lean"
            options = ["--native-images"] if args.native_images else []
            run("scripts/verify_three_pool.py", SOURCE, package, "--rebuild", "--link-peers", proof, *options)
        after = images(root)
        check_change(before, after, args.rename, args.extend)
        if not args.write_only:
            check_export(root, package, proof, after, args.rename, order, native_images=args.native_images)
            if args.recheck:
                recheck(root, package, proof, before, env, native_images=args.native_images)


if __name__ == "__main__":
    main()
