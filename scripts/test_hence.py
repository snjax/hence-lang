"""End-to-end CLI tests with real packages, fresh verifiers and negative controls."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/hence_alpha.py"
SAMPLES = {
    "checked": ROOT / "examples/checked/Square.hence",
    "static": ROOT / "examples/static/Weighted.hence",
    "solver": ROOT / "examples/checked/solvers/Root.hence",
    "update": ROOT / "examples/checked/update/Clock.hence",
    "pipeline": ROOT / "examples/checked/pipeline/Distance.hence",
    "prepared": ROOT / "examples/checked/prepared/Reserve.hence",
    "inventory": ROOT / "examples/inventory/Inventory.hence",
    "ledger": ROOT / "examples/ledgers/Credits.hence",
    "auto": ROOT / "examples/auto/Reserve.hence",
}


def weaken_uniqueness(proof, namespace="Generated"):
    """Keep the real method and deployment proofs but weaken one named obligation."""
    prefix, ns, body = proof.partition(f"namespace Hence.{namespace}\n")
    head, end, tail = body.partition("end UniqueState")
    assert ns and end and head.count("theorem determined :") == 1
    head = head.replace("theorem determined :", "theorem original :")
    return prefix + ns + head + "theorem determined : True := True.intro\n" + end + tail


def weaken_transparency(proof, namespace="Generated"):
    """Replace the peer's tail guarantee while retaining all implementation lemmas."""
    prefix, ns, body = proof.partition(f"namespace Hence.{namespace}\n")
    head, end, tail = body.partition(f"end Hence.{namespace}")
    assert ns and end and head.count("theorem transparent :") == 1
    head = head.replace("theorem transparent :", "theorem originalTail :")
    return prefix + ns + head + "theorem transparent : True := True.intro\n" + end + tail


def run(directory, *args, success=True, contains=""):
    proc = subprocess.run([sys.executable, CLI, *args], cwd=directory, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (proc.returncode == 0) != success or contains not in proc.stdout or "Traceback (" in proc.stdout:
        raise AssertionError(f"Unexpected result for {args}\n{proc.stdout}")
    return proc.stdout


def exercise(root, engine, source, *, explain_only=False):
    print(f"Testing {engine}", flush=True)
    work = root / engine
    work.mkdir()
    if engine == "bundle":
        item = dict(name="Receiver", runtime="stop.hex")
        (work / "stop.hex").write_text("00")
        src = work / "input.json"
        src.write_text(json.dumps(dict(sender="0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266",
                                       nonce=0, items=[item])))
        options = ["--engine", "bundle"]
        run(work, "explain", src, success=False, contains="--engine bundle")
    else:
        # Keep the exact bytes, including the final newline. No name-based dispatch.
        src = work / "unrelated name.hence"
        src.write_bytes(source.read_bytes())
        options = []
        mismatch = {"checked": "solver", "solver": "checked", "ledger": "checked"}.get(engine, "ledger")
        run(work, "explain", src, "--engine", mismatch, success=False, contains="source selects")

    out = "fresh package"
    run(work, "explain", src, *options, contains=f"Profile  {engine} ")
    if explain_only:
        return
    if engine == "update":
        layout = work / "slots.json"
        layout.write_bytes(source.with_suffix(".layout.json").read_bytes())
        options = ["--engine", "update", "--layout", layout.name]
    elif engine == "static":
        target = "0x" + "0200".zfill(40)
        peer = work / "other name.hence"
        peer.write_bytes((ROOT / "examples/checked/Ratio.hence").read_bytes())
        options = ["--at", target, "--peer", peer.name]
        run(work, "build", src, out, success=False, contains="--at")
        run(work, "build", src, out, *options[:2], success=False, contains="--peer")
    report = run(work, "build", src, out, *options, contains="Verified  ")
    if engine == "bundle":
        assert "all invocation sequences rooted in the plan" in report
        assert "theorem executes" in (work / out / "BundleRequest.lean").read_text()
    if engine == "static":
        # Neither the address nor the source of the peer may come from the delivery.
        run(work, "verify", src, out, "--at", target[:-1] + "1", "--peer", peer.name,
            success=False, contains="unexpected address")
        approved = peer.read_bytes()
        peer.write_bytes(approved + b"\n")
        run(work, "verify", src, out, *options, success=False)
        peer.write_bytes(approved)
    if engine == "update":
        if "Stages  1" not in report:
            raise AssertionError(report)
        # The package cannot supply its own storage map. It must match the
        # independently selected layout or the declaration-order default.
        run(work, "verify", src, out, success=False, contains="declared state layout")
        layout.write_text('{"last": 257, "total": 0}')
        run(work, "verify", src, out, *options, success=False, contains="declared state layout")
        layout.write_bytes(source.with_suffix(".layout.json").read_bytes())
    if engine == "solver":
        if "Iteration limit  64" not in report or "successful call frame" in report:
            raise AssertionError(report)
        meter = work / out / "meter.json"
        original = meter.read_bytes()
        meter.write_text(json.dumps(dict(json.loads(original), limit=63)))
        run(work, "verify", src, out, *options, success=False)
        meter.write_bytes(original)
    run(work, "verify", src, out, *options, contains="Verified  ")
    run(work, "build", src, out, *options, success=False, contains="already exists")
    if engine == "bundle":
        (work / "stop.hex").write_text("01")
    else:
        src.write_bytes(source.read_bytes() + b"\n")
    run(work, "verify", src, out, *options, success=False)
    if engine == "bundle":
        (work / "stop.hex").write_text("00")
        code = work / out / "Receiver.runtime.hex"
    else:
        src.write_bytes(source.read_bytes())
        code = work / out / "runtime.hex"
    encoded = code.read_bytes()
    start = 2 if encoded.startswith(b"0x") else 0
    code.write_bytes(encoded[:start] + (b"0" if encoded[start] != 48 else b"1") + encoded[start+1:])
    run(work, "verify", src, out, *options, success=False)
    print(f"Passed {engine}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=[*SAMPLES, "bundle"], action="append")
    parser.add_argument("--explain-only", action="store_true",
                        help="exercise profile selection without issuing packages")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        bad = root / "invalid.hence"
        bad.write_bytes(b"contract Broken { external checked f(n: Nat) = n + }")
        run(root, "build", bad, "invalid", success=False, contains="did not parse")
        if (root / "invalid").exists():
            raise AssertionError("published a failed build")
        if not args.engine or "static" in args.engine:
            samples = SAMPLES["static"].parent
            run(root, "explain", samples / "Supply.hence", contains="Evidence  ABI only")
            run(root, "explain", samples / "Estimated.hence", contains="Evidence  conditional")
            params = ", ".join(f"x{i}: Nat" for i in range(7))
            bad.write_text(f"contract Limit {{ external view f({params}) via Peer }}")
            run(root, "explain", bad, contains="Arguments  7 uint256")
            for xs in (params + ", y: Nat", "x: Nat, x: Nat", "x: address"):
                bad.write_text(f"contract Limit {{ external view f({xs}) via Peer }}")
                run(root, "explain", bad, success=False, contains="did not parse")
        if not args.engine or "solver" in args.engine:
            for name, limit, epsilon in (("Root", 64, 1), ("Band", 4, 513), ("Exact", 255, 0)):
                run(root, "explain", SAMPLES["solver"].with_name(f"{name}.hence"),
                    contains=f"Iteration limit  {limit}\nAbsolute tolerance  {epsilon}\n")
            bad.write_bytes(SAMPLES["solver"].read_bytes().replace(b"64", b"256"))
            run(root, "explain", bad, success=False, contains="iteration limit from 1 to 255")
        for kind in dict.fromkeys(args.engine or [*SAMPLES, "bundle"]):
            exercise(root, kind, SAMPLES.get(kind), explain_only=args.explain_only)


if __name__ == "__main__":
    main()
