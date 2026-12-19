"""Certified views of initialized peers. Use --anvil for actual CREATE and STATICCALL."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_hence import ROOT, run
from test_library_forward import FIRST
from test_view_link import bad_binding
from trust_peer import receipt


def exercise(work, kind):
    peer, client = work / "peer.hence", work / "client.hence"
    approved, out = work / "approved", work / "linked"
    if kind == "parameter":
        peer.write_bytes((ROOT / "examples/auto/Initial.hence").read_bytes())
        client.write_text("""contract Reader {
  external view heldNow() via Initial certified
}
""")
        types, trust = ["uint256"], []
    else:
        original = (ROOT / "examples/auto/Treasury.hence").read_text()
        peer.write_text(original.replace("  external view treasury()", """  external view remainder(first: Nat, second: Nat) = funds - first - second
  external view treasury()"""))
        client.write_text("""contract Viewer {
  external view remainder(x: Nat, y: Nat) via Treasury certified
  external view balance() via Treasury certified
}
""")
        types, trust = ["address", "uint256", "address"], ["--trust", "native"]

    opts = ["--at", FIRST, "--peer", peer, "--peer-package", approved, *trust]
    run(work, "build", peer, approved, *trust, contains="Verified")
    run(work, "build", client, out, *opts, contains=f"append {32 * len(types)} ABI argument bytes")
    check(peer, client, approved, out, kind, types, opts)
    return out


def check(peer, client, approved, out, kind, types, opts):
    work = client.parent
    report = json.loads((out / "assumptions.json").read_text())
    ctor = report["constructor"]
    if (ctor["profile"] != kind or ctor["arguments"] != types or ctor["argumentBytes"] != 32 * len(types)
            or not report["history"]["theorem"].endswith(".Versioned.history")
            or report["runtimeCodeCheck"] or any(r["assume"] for r in report["methods"])):
        raise AssertionError(report)
    for key in ("creation.hex", "runtime.hex", "abi.json"):
        if (out / f"peer-{key}").read_bytes() != (approved / key).read_bytes():
            raise AssertionError(f"peer file changed at {key}")

    def reject(name, options=opts):
        run(work, "verify", client, out, *options, success=False, contains=name)

    if kind == "batch":
        receipt("native", approved, out)
        reject("strict scalar package", opts[:-2])
    else:
        # The client must keep the exact constructor prefix, never a sample deployment.
        creation = out / "peer-creation.hex"
        data = creation.read_bytes()
        creation.write_bytes(data.rstrip() + b"00" * 32 + b"\n")
        reject("peer-creation.hex")
        creation.write_bytes(data)
        path = out / "assumptions.json"
        saved = path.read_bytes()
        report["constructor"]["argumentBytes"] = 0
        path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        reject("assumptions.json")
        path.write_bytes(saved)

        # Recomputing every digest must not allow a different CREATE with the same runtime.
        manifest, init = approved / "manifest.json", approved / "creation.hex"
        hashes, code = manifest.read_bytes(), init.read_bytes()
        init.write_bytes(code.rstrip() + b"00\n")
        revised = json.loads(hashes)
        revised["creation.hex"] = hashlib.sha256(init.read_bytes()).hexdigest()
        manifest.write_text(json.dumps(revised, indent=2, sort_keys=True) + "\n")
        reject("proof differs from required statement")
        manifest.write_bytes(hashes)
        init.write_bytes(code)
        bad_binding(peer, client, out, kind=kind)
    run(work, "verify", client, out, *opts, contains="Peer package matched")
    print(f"Replayed {kind} peer with {types} and rejected mismatched evidence.", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true")
    args = cli.parse_args()
    with TemporaryDirectory() as root:
        packages = []
        for kind in ("parameter", "batch"):
            work = Path(root) / kind
            work.mkdir()
            packages.append(exercise(work, kind))
        if args.anvil:
            subprocess.run([sys.executable, ROOT / "bench/view_constructor.py", *packages], check=True)
