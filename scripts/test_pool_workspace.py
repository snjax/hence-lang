"""Test private ThreePool import reuse. Add --linked for timed, real CLI replays."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from unittest.mock import patch

import pool_workspace as ws


def snapshots(root):
    """Exercise the cache with tiny stand-ins, including contended readers and writers."""
    artifact = Path("lib/lean/FormalEVM/Sample.olean")
    base = root / ".lake/build" / artifact
    base.parent.mkdir(parents=True)
    base.write_bytes(b"base")

    def workspace(n):
        copy = root / str(n)
        copy.mkdir()
        return copy

    def publish(n, key):
        copy = workspace(n)
        assert not ws._seed(copy)
        (copy / ".lake/build" / artifact).write_bytes(key)
        (copy / "report").write_bytes(b"untrusted")
        ws._publish(copy, key)

    def restore(n, key):
        copy = workspace(n)
        hit = ws._seed(copy, key)
        assert set(copy.iterdir()) == {copy / ".lake"}
        path = copy / ".lake/build" / artifact
        assert path.read_bytes() == (key if hit else b"base")
        path.write_bytes(b"private")
        return hit

    with patch.object(ws, "ROOT", root):
        publish(0, b"left")
        assert restore(1, b"left") and restore(2, b"left")
        assert not restore(3, b"other")
        publish("fee", b"market-slices:998")
        assert restore("hit", b"market-slices:998")
        snapshot = workspace("partial")
        digest = ws._seed(snapshot, b"market-slices:998")
        assert digest
        ws._publish(snapshot, b"market-slices:998", digest)
        extra = Path("lib/lean/FormalEVM/History.olean")
        (snapshot / ".lake/build" / extra).write_bytes(b"extra")
        ws._publish(snapshot, b"market-slices:998", digest)
        updated = workspace("updated")
        assert ws._seed(updated, b"market-slices:998") != digest
        assert (updated / ".lake/build" / extra).read_bytes() == b"extra"
        assert not restore("miss", b"market-slices:999")
        assert restore("pool", b"left")
        assert base.read_bytes() == b"base"
        cached = root / ".lake/three-pool-local-v1/build" / artifact
        cached.write_bytes(b"lost")
        assert not restore(4, b"left")

        def run(n):
            key = b"left" if n % 2 else b"right"
            (publish if n % 3 == 0 else restore)(n, key)

        with ThreadPoolExecutor(max_workers=4) as workers:
            list(workers.map(run, range(5, 29)))
        assert restore(29, b"left") != restore(30, b"right")
        assert base.read_bytes() == b"base"


def inputs(root):
    # The tree being hashed is the actual frozen input to compilation.
    package = ws.ROOT / "examples/historical"
    ws._sources(root, package)
    assert not (root / "examples/historical").exists()
    initial = ws._digest(root)
    for rel in ("lean-toolchain", "backend/three_pool.py", ws.SOURCE / "ThreePool.fem",
                ws.SOURCE / "Math.lean", "examples/checked/solvers/Reserve.fem"):
        path = root / rel
        saved = path.read_bytes()
        stat = path.stat()
        path.write_bytes(bytes([saved[0] ^ 1]) + saved[1:])
        os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
        assert ws._digest(root) != initial, rel
        path.write_bytes(saved)
    assert ws._digest(root) == initial


def linked(root):
    ws.stage(root)
    source = root / "examples/historical/ThreePool.fem"
    package = root / "Delivery"
    stamp = root / ".lake/three-pool-local-v1/stamp"
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH")}

    def replay(cmd, selected=source, reject=None):
        start = monotonic()
        result = subprocess.run(
            [sys.executable, "-Bu", "scripts/fem.py", cmd, selected, package,
             "--engine", "three-pool-linked", "--trust", "native"],
            env=env, cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"{cmd} {'reject' if reject else 'accept'} {monotonic() - start:.2f}s", flush=True)
        if reject:
            assert result.returncode and reject in result.stdout, result.stdout[-4000:]
            return
        assert not result.returncode, result.stdout[-4000:]
        return json.loads(result.stdout.splitlines()[-1])

    assert not stamp.exists()
    delivery = replay("build")
    saved = stamp.stat().st_mtime_ns
    assert replay("verify") == delivery
    assert stamp.stat().st_mtime_ns == saved
    changed = root / "Changed.fem"
    changed.write_bytes(source.read_bytes().replace(b"301", b"302"))
    assert changed.read_bytes() != source.read_bytes()
    replay("verify", changed, "Packaged DSL differs from the selected source")
    runtime = package / "runtime.hex"
    raw = runtime.read_bytes()
    runtime.write_bytes(raw[:-3] + f"{int(raw[-3:-1],16) ^ 1:02x}\n".encode())
    replay("verify", reject="native_decide")
    assert stamp.stat().st_mtime_ns == saved


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    work = ws.ROOT / ".work"
    work.mkdir(exist_ok=True)
    for test in (snapshots, inputs, linked) if args.linked else (snapshots, inputs):
        with TemporaryDirectory(dir=work) as tmp:
            test(Path(tmp))
    print("ThreePool workspace reuse checked.")


if __name__ == "__main__":
    main()
