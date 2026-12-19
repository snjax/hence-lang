"""Replay unrestricted and assumed view groups and reject altered evidence."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from test_hence import ROOT, run
from test_library_forward import FIRST


def bad_guard(source, folder):
    """Generate a self-consistent candidate with a broken returndata check.
    The failed obligation must be the Lean runtime check, independent of CLI
    package reconstruction, the constructor and the price proof."""
    import checked
    import prove
    import verify
    import view_router

    good = bytes.fromhex((folder / "runtime.hex").read_text())
    rt = good.replace(bytes.fromhex("fa3d601f1016"), bytes.fromhex("fa3d601e1016"), 1)
    if rt == good:
        raise AssertionError("missing return-size check")
    init = checked.initcode(rt)
    base, _, total = prove.prices(rt, init)
    cert, expected, binding = view_router.documents(source.read_bytes(), FIRST, init, rt, base, total)
    with TemporaryDirectory() as tmp:
        try:
            verify.replay({"Certificate.lean": cert}, Path(tmp), expected, binding)
        except SystemExit as error:
            if "program" not in str(error) or "decide" not in str(error):
                raise
        else:
            raise AssertionError("kernel accepted a router returning short replies")
    print("Lean rejected the 31-byte reply threshold with matching creation bytes and prices.")


def exercise(work, *, anvil=False, controls=False):
    source = work / "client.hence"
    out, plain = work / "router", work / "abi"
    original = (ROOT / "examples/static/Quotes.hence").read_text()
    claim = "result = amount + fee"
    options = ["--at", FIRST]
    source.write_text(original)
    run(work, "explain", source, contains="unproved, on valid reply assume " + claim)
    run(work, "build", source, out, *options, contains="No runtime check of the equations")
    report = json.loads((out / "assumptions.json").read_text())
    if (report["peer"] != "Market" or report["target"] != FIRST or
            [(m["method"], m["mode"], m["assume"]) for m in report["methods"]] !=
            [("latest", "abi", None), ("gross", "assumed", claim), ("net", "abi", None)]):
        raise AssertionError(report)
    if anvil:
        result = subprocess.run([sys.executable, ROOT / "bench/view_router.py", out], cwd=work,
                                check=True, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        # The assumed sum for (1,2) is 3. The test peer returns 68 instead.
        # All complete, successful words must pass the wire check.
        if "96 static calls, 36 successes, 12 successful replies on assumed methods" not in result.stdout:
            raise AssertionError(result.stdout)
    if controls:
        bad_guard(source, out)

    def reject(reason, args=options):
        run(work, "verify", source, out, *args, success=False, contains=reason)

    reject("require a certified method", [*options, "--peer", source])
    reject("require a certified method", [*options, "--peer-package", out])
    reject("--trust requires", [*options, "--trust", "native"])
    reject("runtime.hex", ["--at", "0x" + "abcd".zfill(40)])
    for contents, reason in (
        (original.replace("amount + fee", "amount - fee"), "assumptions.json"),
        (original.replace("gross", "net"), "duplicate forwarded method"),
        (original.replace("Market", "Other", 1), "single peer"),
        (original.replace("Market", "Market certified", 1), "expected external view"),
        (original.replace("fee: UInt", "fee: bool", 1), "seven UInt"),
        (original + "\n", "Certificate.lean"),
    ):
        source.write_text(contents)
        reject(reason)
    source.write_text(original)
    for key, replacement in (("assumptions.json", "{}"), ("runtime.hex", "00"),
                             ("creation.hex", "ff"), ("Certificate.lean", "-- altered")):
        path = out / key
        old = path.read_bytes()
        path.write_text(replacement)
        reject(key)
        path.write_bytes(old)
    run(work, "verify", source, out, *options, contains=claim)
    print("Verified all mixed entries and rejected 14 package or source substitutions.", flush=True)

    source.write_text(original.replace("    assume " + claim + "\n", ""))
    reject("assumptions.json")
    run(work, "build", source, plain, *options, contains="ABI only, result unrestricted")
    for key in ("runtime.hex", "creation.hex", "meter.json", "abi.json"):
        if (plain / key).read_bytes() != (out / key).read_bytes():
            raise AssertionError(f"proof-only assumption affected {key}")
    for key in ("Certificate.lean", "assumptions.json"):
        if (plain / key).read_bytes() == (out / key).read_bytes():
            raise AssertionError(f"missing source binding in {key}")
    print("Dropping the premise keeps both images identical and changes the certified statement.")


def wide(work, *, anvil=False):
    source, out = work / "wide.hence", work / "wide"
    rows = [f"external view v{n}({', '.join(f'x{i}: Nat' for i in range(n))}) via Data" for n in range(8)]
    source.write_text("contract Wide {\n  " + "\n  ".join(rows) + "\n}\n")
    run(work, "build", source, out, "--at", FIRST, contains="Kernel replay completed")
    if anvil:
        subprocess.run([sys.executable, ROOT / "bench/view_router.py", out], cwd=work, check=True)
    print("Checked all eight argument widths with the long creation header.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--anvil", action="store_true", help="exercise the deployed images on Cancun")
    cli.add_argument("--controls", action="store_true", help="submit an incorrect runtime to Lean")
    cli.add_argument("--wide", action="store_true", help="also build a client with each arity from 0 to 7")
    args = cli.parse_args()
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp), anvil=args.anvil, controls=args.controls)
        if args.wide:
            wide(Path(tmp), anvil=args.anvil)
