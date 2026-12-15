"""Optional long test: change only the trusted ThreePool DSL and replay all linked proofs.

Run python3 scripts/test_three_pool_rebuild.py [--rename] [--reverse] [--extend] [--native-images]. Use --write-only to
exercise the compiler and generated images without the full Lean replay.
"""
import argparse
from contextlib import nullcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path("FormalEVM/DSL/ThreePool")
CODE = Path("FormalEVM/ThreePool/Code.lean")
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


def stage(root):
    """Use only local sources. Never hard-link mutable files or inherit .work."""
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "FormalEVM.lean"):
        shutil.copy2(ROOT / name, root / name)
    for name in ("experiment/dispatch/erc20.selectors.json", "experiment/curve/abi.json"):
        (root / name).parent.mkdir(parents=True)
        shutil.copy2(ROOT / name, root / name)
    ignore = shutil.ignore_patterns(".git", ".work", ".lake", "__pycache__")
    for name in ("FormalEVM", "backend", "scripts", "examples"):
        shutil.copytree(ROOT / name, root / name, ignore=ignore)
    # Reuse Lake's dependency hashes, but leave the checkout and its lock untouched.
    cache = ROOT / ".lake"
    lock = cache / "fem-build.lock"
    if (cache / "build").is_dir():
        with lock.open("rb") if lock.is_file() else nullcontext() as stream:
            if stream:
                fcntl.flock(stream, fcntl.LOCK_SH)
            (root / ".lake").mkdir()
            subprocess.run(["cp", "-a", "--reflink=auto", cache / "build", root / ".lake"], check=True)
    assert not (root / ".work").exists() and not (root / ".git").exists()


def mutate(root, rename, reorder=False, extend=False):
    def replace(name, old, new):
        path = root / SOURCE / name
        text = path.read_text()
        if text.count(old) != 1:
            raise AssertionError(f"expected one {old!r} in {name}")
        path.write_text(text.replace(old, new))

    replace("Liquidity.lean", "mulDiv fee 3 8", "mulDiv fee 301 800")
    replace("State.lean", '"AddLiquidity"', '"Contributed"')
    if rename:
        replace("Contract.lean", "external add_liquidity(", "external contribute(")
    if extend:
        replace("State.lean", "def all := [", """def postponed : Event := ⟨"FeePostponed",[deadline,u]⟩

def all := [""")
        replace("State.lean", ",fee,ramp,stop]", ",fee,ramp,stop,postponed]")
        replace("Contract.lean", "  external apply_new_fee(", """  external postpone_fee(delay: uint256) => do
    require (msg.sender = s.owner ∧ 0 < s.feeDeadline ∧ 0 < delay)
    let deadline ← add s.feeDeadline delay
    emit {s with feeDeadline := deadline} Events.postponed [deadline,delay]

  external apply_new_fee(""")
        replace("Contract.lean", "  view coins(", """  view kill_deadline() : uint256 => pure s.killDeadline
  view coins(""")
    if reorder or extend:
        contract = root / SOURCE / "Contract.lean"
        source = contract.read_text()
        rows = list(re.finditer(r"(?m)^  (?:external|view) (\w+)\(", source))
        assert len(rows) == (40 if extend else 38)
        if not reorder:
            return [r[1] for r in rows]
        start, end = rows[0].start(), source.index("\n}", rows[-1].start())
        bounds = [r.start() for r in rows] + [end]
        blocks = [source[a:b].rstrip() for a, b in zip(bounds, bounds[1:])]
        contract.write_text(source[:start] + "\n\n".join(reversed(blocks)) + source[end:])
        return [r[1] for r in reversed(rows)]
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
    assert report["theorem"] == "FormalEVM.Request.delivered" and report["policy"] == "native"
    assert report["sourceProofSHA256"] == digest(proof.read_bytes())
    expected = {
        "decide (FormalEVM.IR.Auto.FrameProof.Remote.checks FormalEVM.ThreePool.roles "
        "[FormalEVM.CurveLP.code, FormalEVM.Token.code, FormalEVM.Token.code, FormalEVM.Token.code] "
        "= true) = true"
    }
    if native_images:
        for image, target in (("boot", "ThreePool.init"), ("body", "ThreePool.code"),
                              ("lpImage", "CurveLP.code"), ("coinImage", "Token.code")):
            expected.add(f"decide (FormalEVM.Request.{image} = FormalEVM.{target}) = true")
    extra = report["additional"]
    assert [a["provider"] for a in extra] == ["native_decide"] * len(expected)
    claims = {" ".join(a["claim"].split()) for a in extra}
    assert claims == expected, claims ^ expected


def check_export(root, package, proof, after, rename, order=None, *, native_images=False):
    for name, data in after.items():
        assert (package / name).read_bytes() == b"0x" + data.hex().encode() + b"\n", name
    for name in ("Liquidity.lean", "State.lean", "Contract.lean"):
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
    text = proof.read_text()
    assert "theorem delivered : Required" in text and "ThreePool.Linked boot body lpImage coinImage" in text
    prefix = re.search(r"def boot : EVM.Bytes := (\[[^]]*\]) \+\+ body", text)
    boot = bytes(json.loads(prefix[1])) + literal(text, "body") if prefix else literal(text, "boot")
    assert boot == after["creation.hex"]
    assert literal(text, "body") == after["runtime.hex"]
    for role, name in (("lpImage", "curve_lp"), ("coinImage", "token")):
        image = (root / f"backend/{name}.runtime.hex").read_text().strip()
        assert literal(text, role) == bytes.fromhex(image.removeprefix("0x"))
    check_linked_trust(proof, native_images)
    print("Verified the modified ABI, exact exported images and linked proof with native trust report.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rename", action="store_true", help="also change the public method to contribute")
    parser.add_argument("--reverse", action="store_true", help="reverse the DSL method declarations")
    parser.add_argument("--extend", action="store_true", help="add a getter, an action and an event")
    parser.add_argument("--write-only", action="store_true", help="skip export and linked proof replay")
    parser.add_argument("--native-images", action="store_true", help="use and audit native image equality checks")
    args = parser.parse_args()
    if args.native_images and args.write_only:
        parser.error("--native-images requires a linked proof")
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


if __name__ == "__main__":
    main()
