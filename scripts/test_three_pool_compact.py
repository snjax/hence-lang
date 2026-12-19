"""Replay the measured compact ThreePool layout and all linked proofs in a private copy.

Run python3 scripts/test_three_pool_compact.py [--native-images]. The two
runtime hashes must match bench/bucket_tail.py --check on the same checkout.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_three_pool_rebuild import ROOT, SOURCE, check_linked_trust, digest, images, literal, stage


def generate():
    """Reject a stale layout and restore the stock artifacts before the regular package export."""
    from backend import fixed, three_pool

    assert Path.cwd() == ROOT == fixed.ROOT and not (ROOT / ".git").exists()
    legacy = images(ROOT)
    init, code, mode = three_pool.candidate(check=True, compact_tail=False)
    assert legacy == {"runtime.hex": code, "creation.hex": init}
    three_pool.sync(three_pool.artifacts(compact_tail=False), write=False)
    try:
        three_pool.candidate(check=True)
    except ValueError as exc:
        if "stale artifact" not in str(exc):
            raise
    else:
        raise AssertionError("stock layout accepted legacy artifacts")
    init, code, compact_mode = three_pool.candidate(write=True)
    assert mode == compact_mode
    after = images(ROOT)
    assert after == {"runtime.hex": code, "creation.hex": init}
    for key, data in after.items():
        old = legacy[key]
        assert len(old) > len(data)
        print(f"{key} {len(old)} {digest(old)} -> {len(data)} {digest(data)}")
    assert three_pool.candidate(check=True, compact_tail=True) == (init, code, compact_mode)
    three_pool.sync(three_pool.artifacts(), write=False)


def exercise(root, native_images):
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

    def run(*command):
        subprocess.run([sys.executable, "-Bu", *command], env=env, cwd=root, check=True)

    run("backend/three_pool.py", "--write", "--legacy-tail")
    legacy = images(root)
    run("-c", "import sys; sys.path.insert(0,'scripts'); import test_three_pool_compact as test; test.generate()")
    measured = json.loads((ROOT / "bench/results/bucket-tail.json").read_text())["threePool"]["images"]
    expected = images(root)
    assert expected == images(ROOT), "stock images differ after regenerating from the DSL"
    for mode, generated in (("default", legacy), ("compact", expected)):
        runtime = generated["runtime.hex"]
        assert digest(runtime) == measured[mode]["runtimeSha256"], f"stale {mode} benchmark"
        assert len(runtime) == measured[mode]["bytes"]
    proof = root / "Linked.lean"
    flags = ["--native-images"] if native_images else []
    run("scripts/verify_three_pool.py", SOURCE, "Pool", "--export", "--link-peers", proof, *flags)
    assert (root / "Pool/ThreePool.hence").read_bytes() == (root / SOURCE / "ThreePool.hence").read_bytes()
    for name, data in expected.items():
        assert (root / "Pool" / name).read_bytes() == b"0x" + data.hex().encode() + b"\n"
    check_linked_trust(proof, native_images)
    text = proof.read_text()
    assert "theorem delivered : Required" in text and "ThreePool.Linked boot body lpImage coinImage" in text
    body = literal(text, "body")
    prefix = re.search(r"def boot : EVM.Bytes := (\[[^]]*\]) \+\+ body", text)
    boot = bytes(json.loads(prefix[1])) + body if prefix else literal(text, "boot")
    assert boot == expected["creation.hex"] and body == expected["runtime.hex"]
    for role, name in (("lpImage", "curve_lp"), ("coinImage", "token")):
        raw = (root / f"backend/{name}.runtime.hex").read_text().strip()
        assert literal(text, role) == bytes.fromhex(raw.removeprefix("0x"))
    print("Verified compact ThreePool, its linked peers and recorded trust assumptions.")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-images", action="store_true", help="audit native_decide for bytecode equalities")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="three-pool-compact-", dir=work) as tmp:
        root = Path(tmp)
        stage(root)
        exercise(root, args.native_images)


if __name__ == "__main__":
    main()
