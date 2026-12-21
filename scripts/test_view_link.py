"""Strict scalar peer linking, malformed packages and negative kernel controls."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_hence import ROOT, run, weaken_transparency, weaken_uniqueness
from test_library_forward import FIRST


def wide(work):
    """A distinct peer, the upper arity boundary and shared selector profiles."""
    peer, client = work / "counter.hence", work / "reader.hence"
    peer.write_text("""contract Counter {
  state count: Nat
  external view take(x: Nat, y: Nat) = count - y
  external view pick(x: Nat, y: Nat) = x - count
  external view wide(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat) = count - g
}
""")
    approved = work / "counter"
    run(work, "build", peer, approved, contains="Verified")
    for offset, selection in enumerate((
        "take(x: Nat, y: Nat)",
        "wide(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat, g: Nat)",
    )):
        client.write_text(f"""contract Reader {{
  external view pick(u: Nat, v: Nat) via Counter certified
  external view {selection} via Counter certified
}}
""")
        run(work, "build", client, work / f"selection{offset}", "--at", FIRST, "--peer", peer,
            "--peer-package", approved, contains="Peer package matched")
    print("Replayed binary and seven-argument views from a second scalar peer.", flush=True)


def bad_binding(source, client, package, *, kind=None):
    """Check peer bytecode, uniqueness and suffix transparency in the independent theorem."""
    import checked
    import verify
    import view_link

    def image(key):
        return bytes.fromhex((package / key).read_text().strip().removeprefix("0x"))

    meter = json.loads((package / "meter.json").read_text())

    def reject(boot, runtime, proof, marker):
        _, expected, binding = view_link.documents(
            client.read_bytes(), FIRST, image("creation.hex"), image("runtime.hex"),
            meter["creationIntrinsic"], meter["deployment"], source.read_bytes(),
            boot, runtime, b"", kind)
        with TemporaryDirectory(dir=checked.WORK) as tmp:
            try:
                verify.replay({"Certificate.lean": proof}, Path(tmp), expected, binding)
            except SystemExit as ex:
                if "Request.lean" not in str(ex) or marker not in str(ex):
                    raise
            else:
                raise AssertionError(f"kernel skipped peer binding for {marker}")

    boot, runtime = image("peer-creation.hex"), image("peer-runtime.hex")
    proof = (package / "Certificate.lean").read_text()
    if kind is None:
        reject(boot, runtime + bytes([0]), proof, "StaticViews.paired")
    else:
        reject(boot + bytes([0]), runtime, proof, "StaticViews.paired")
    reject(boot, runtime, weaken_uniqueness(proof), "Generated.UniqueState.determined")
    reject(boot, runtime, weaken_transparency(proof), "Generated.transparent")
    print("Kernel rejected a changed peer image and weaker uniqueness and calldata theorems.", flush=True)


def exercise(work, *, anvil=False, controls=False):
    client, peer = work / "client.hence", work / "source.hence"
    original = (ROOT / "examples/static/LimitsView.hence").read_bytes()
    source = (ROOT / "examples/static/Limits.hence").read_bytes()
    client.write_bytes(original)
    peer.write_bytes(source)
    out, approved = work / "linked", work / "peer"
    options = ["--at", FIRST, "--peer", peer, "--peer-package", approved]
    run(work, "explain", client, contains="scalar peer")
    run(work, "build", peer, approved, contains="Verified")
    run(work, "build", client, out, *options, contains="Strict replay completed for both")
    for key in ("runtime.hex", "creation.hex", "abi.json"):
        if (out / f"peer-{key}").read_bytes() != (approved / key).read_bytes():
            raise AssertionError(f"pinned peer changed at {key}")
    report = json.loads((out / "assumptions.json").read_text())
    if ([m["method"] for m in report["methods"]] != ["remaining", "available"]
            or any(m["assume"] or m["mode"] != "certified" for m in report["methods"])
            or report["runtimeCodeCheck"] or not report["assumptions"]
            or report["target"] != FIRST or report["verification"] != "strict"):
        raise AssertionError(report)
    print("Built a certified mutable peer and a read-only subset with distinct arities.", flush=True)
    if anvil:
        subprocess.run([sys.executable, ROOT / "bench/view_link.py", out], cwd=work, check=True)

    def reject(reason, args=options):
        run(work, "verify", client, out, *args, success=False, contains=reason)

    reject("require --peer and --peer-package", options[:4])
    reject("non-precompile address", ["--at", "0x" + "1".zfill(40), *options[2:]])
    reject("--trust requires", [*options, "--trust", "native"])
    policy = approved / "trust.json"
    policy.write_text('{"profile":"z3"}')
    reject("strict scalar package")
    policy.unlink()

    for path, replacement, reason in (
        (peer, source + b"\n", "source mismatch"),
        (client, original.replace(b"remaining", b"book"), "not a pure or view method"),
        (client, original.replace(b"available()", b"available(k: Nat)"), "ABI mismatch"),
        (client, original.replace(b" certified", b"", 1), "all forwarded views must be certified"),
        (out / "assumptions.json", b"{}", "assumptions.json"),
        (out / "Certificate.lean", b"-- altered", "Certificate.lean"),
        (out / "peer-runtime.hex", b"0x00\n", "peer-runtime.hex"),
    ):
        old = path.read_bytes()
        path.write_bytes(replacement)
        reject(reason)
        path.write_bytes(old)

    # Recompute every digest after appending a STOP to the peer runtime.
    # It is the reconstructed proof, not the manifest, that rules out the edit.
    runtime, manifest = approved / "runtime.hex", approved / "manifest.json"
    code, hashes = runtime.read_bytes(), manifest.read_bytes()
    runtime.write_bytes(code.rstrip() + b"00\n")
    revised = json.loads(hashes)
    revised["runtime.hex"] = hashlib.sha256(runtime.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(revised, sort_keys=True, indent=2) + "\n")
    reject("proof differs from required statement")
    runtime.write_bytes(code)
    manifest.write_bytes(hashes)
    print("Rejected source, ABI, bytecode, recomputed manifest and trust substitutions.", flush=True)
    run(work, "verify", client, out, *options, contains="Peer package matched")
    if controls:
        bad_binding(peer, client, out)
        client.write_bytes(original.replace(b"  external view available() via Limits certified\n", b""))
        run(work, "build", client, work / "single", *options, contains="Peer package matched")
    print("Independent verification succeeded.", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true")
    cli.add_argument("--wide", action="store_true", help="exercise two more view groups on a second peer")
    cli.add_argument("--controls", action="store_true",
                     help="replay an invalid binding and build a singleton client")
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), anvil=args.anvil, controls=args.controls)
        if args.wide:
            wide(Path(tmp))
