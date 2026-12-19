"""Exercise pinned external builds, changed sources and strict trust via the CLI."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_hence import ROOT, run


def exercise(work):
    peer = work / "math.hence"
    peer.write_text("""contract Quote {
  external checked cost(base: Nat, rate: Nat) = (base + rate) * (base + rate)
}
""")
    client = work / "caller.hence"
    client.write_text("""contract Order {
  external view cost(x: Nat, y: Nat) via Quote certified
}
""")
    baseline = work / "approved"
    optimized = work / "new"
    out = work / "linked"
    call = ["--at", "0x" + "0200".zfill(40), "--peer", peer.name]
    pin = [*call, "--peer-package", baseline.name]
    subprocess.run([sys.executable, ROOT / "scripts/checked.py", peer, "--baseline",
                    "--out", baseline], cwd=work, check=True)
    run(work, "build", peer, optimized, contains="Verified")
    if (baseline / "runtime.hex").read_bytes() == (optimized / "runtime.hex").read_bytes():
        raise AssertionError("expected two distinct verified implementations")

    run(work, "build", client, out, *pin, contains="Peer package matched")
    for name in ("runtime.hex", "creation.hex", "plan.json", "meter.json"):
        if (out / f"peer-{name}").read_bytes() != (baseline / name).read_bytes():
            raise AssertionError(f"recompiled the peer instead of using the supplied {name}")

    def reject(message, options=pin):
        run(work, "verify", client, out, *options, success=False, contains=message)

    # A different valid compilation of the exact same source is insufficient.
    reject("linked peer differs", [*call, "--peer-package", optimized.name])
    reject("--peer-package requires --peer", [*call[:2], *pin[-2:]])
    reject("--trust requires", [*pin, "--trust", "native"])
    policy = baseline / "trust.json"
    policy.write_text('{"profile": "z3"}')
    reject("strict checked package")
    policy.unlink()

    # A new source revision or an edit to the supplied proof must be visible.
    for path, content, message in (
            (peer, peer.read_bytes() + b"\n", "peer certificate differs"),
            (baseline / "Certificate.lean", b"-- not the proof", "peer certificate differs"),
            (out / "peer-plan.json", b"[]", "linked peer differs"),
            (baseline / "abi.json", b"[]", "peer ABI differs")):
        original = path.read_bytes()
        path.write_bytes(content)
        reject(message)
        path.write_bytes(original)
    run(work, "verify", client, out, *pin, contains="Peer package matched")
    print("Pinned peer verified. Substitutions and incompatible trust policies rejected.")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        exercise(Path(folder))
