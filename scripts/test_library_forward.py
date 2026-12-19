"""End-to-end certified library client generation and independent CLI replay."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

from test_hence import ROOT, run

FIRST = "0x5fbdb2315678afecb367f032d93f642f64180aa3"


def exercise(work, *, anvil=False):
    peer, client = work / "external.hence", work / "client.hence"
    peer.write_bytes((ROOT / "examples/libraries/PoolMath.hence").read_bytes())
    client.write_bytes((ROOT / "examples/static/SelectedMath.hence").read_bytes())
    approved, out = work / "approved", work / "linked"
    options = ["--at", FIRST, "--peer", peer.name, "--peer-package", approved.name]
    run(work, "explain", client, contains="binary pure library")
    subprocess.run([sys.executable, ROOT / "scripts/library.py", peer, "--output", approved],
                   cwd=work, check=True)
    run(work, "build", client, out, *options, contains="Peer package matched")
    for p in approved.iterdir():
        if p.name not in ("abi.json", "Certificate.lean"):
            if (out / ("peer-" + p.name)).read_bytes() != p.read_bytes():
                raise AssertionError(f"linked peer differs at {p.name}")
    methods = json.loads((out / "abi.json").read_text())
    if [m["name"] for m in methods] != ["ratio", "average"]:
        raise AssertionError("selected subset or ABI order changed")
    if anvil:
        test = subprocess.run([sys.executable, ROOT / "bench/library_forward.py", out],
                              cwd=work, text=True, check=True, stdout=subprocess.PIPE)
        print(test.stdout, end="")
        if "6 static calls, 5 successes, 2 hidden methods rejected" not in test.stdout:
            raise AssertionError("expected two hidden selectors and one failed child")

    def reject(message, args=options):
        run(work, "verify", client, out, *args, success=False, contains=message)

    reject("--trust requires", [*options, "--trust", "native"])
    reject("non-precompile address", ["--at", "0x" + "1".zfill(40), *options[2:]])
    reject("require --peer", options[:2])
    reject("differs from reconstruction", ["--at", "0x" + "0100".zfill(40), *options[2:]])
    policy = approved / "trust.json"
    policy.write_text('{"profile":"native"}')
    reject("requires a strict library")
    policy.unlink()

    raw = client.read_bytes()
    for path, replacement, message in (
        (client, raw.replace(b"ratio", b"missing"), "not in the approved library"),
        (client, raw.replace(b"ratio", b"total"), "differs from reconstruction"),
        (client, raw.replace(b"ratio", b"average"), "duplicate forwarded method"),
        (client, raw.replace(b"PoolMath", b"Different", 1), "single certified library"),
        (peer, peer.read_bytes() + b"\n", "no reconstructed strict proof"),
        (approved / "Certificate.lean", b"-- changed", "no reconstructed strict proof"),
        (out / "Certificate.lean", b"-- changed", "certificate differs"),
        (out / "peer-runtime.hex", b"00\n", "peer-runtime.hex"),
        (out / "runtime.hex", b"00\n", "runtime.hex"),
    ):
        previous = path.read_bytes()
        path.write_bytes(replacement)
        reject(message)
        path.write_bytes(previous)

    run(work, "verify", client, out, *options, contains="Peer package matched")
    print("Verified a certified subset, rejected hidden methods and mismatched installations.")


def linear(work, *, anvil=False):
    """Exercise the non-hash dispatcher and previous certificate format."""
    import library

    peer, client = work / "limits.hence", work / "public.hence"
    peer.write_text("""contract Limits {
  external pure move(p: Nat, t: Nat) = p - t
  external pure increase(p: Nat, t: Nat) = p + t
  external pure scale(x: Nat, rate: Nat) = x * rate
}
""")
    client.write_text("""contract Public {
  external view increase(a: Nat, b: Nat) via Limits certified
  external view scale(a: Nat, b: Nat) via Limits certified
  external view move(a: Nat, b: Nat) via Limits certified
}
""")
    out, pin = work / "linear", work / "previous"
    options = ["--at", FIRST, "--peer", peer.name]
    run(work, "build", client, out, *options, contains="Kernel replay completed")
    if "theorem checkHead" not in (out / "Certificate.lean").read_text():
        raise AssertionError("the linear dispatcher should check its head with abstract rows")
    if anvil:
        subprocess.run([sys.executable, ROOT / "bench/library_forward.py", out],
                       cwd=work, check=True)

    # Construct the exact previous proof text. Every executable artifact,
    # including the inline fragments, must be byte-identical across versions.
    subprocess.run([sys.executable, ROOT / "scripts/library.py", peer, "--output", pin],
                   cwd=work, check=True)
    old = library.package(peer.read_text(), work, branch=True, legacy=True)
    for k, v in old.items():
        if k == "Certificate.lean":
            if (pin / k).read_text() == v:
                raise AssertionError("previous and current proof renderings should differ")
            (pin / k).write_text(v)
        elif (out / ("peer-" + k)).read_text() != v or (pin / k).read_text() != v:
            raise AssertionError(f"linear layout changed in {k}")
    subprocess.run([sys.executable, ROOT / "scripts/library.py", peer, "--output", pin, "--check"],
                   cwd=work, check=True)
    options += ["--peer-package", pin.name]
    run(work, "verify", client, out, *options, contains="Peer package matched")
    (pin / "Certificate.lean").write_text(old["Certificate.lean"] + "\n")
    run(work, "verify", client, out, *options, success=False, contains="no reconstructed strict proof")
    print("Verified all three linear rows and the exact previous peer rendering.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true", help="run the deployed images with the pinned tools")
    cli.add_argument("--linear", action="store_true", help="include a three-row peer and old proof format")
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), anvil=args.anvil)
        if args.linear:
            linear(Path(tmp), anvil=args.anvil)
