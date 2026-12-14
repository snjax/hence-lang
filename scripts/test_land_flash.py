"""Fast offline checks of the Flash linker and all eight submitted files.

Pass --full to also replay the generated package and check altered claims.
"""
import argparse
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import land_flash as linker


def suite():
    p = linker.Profile()
    case = linker.allowance.inputs(linker.ROOT / "examples/flash/allowance.json")
    files = linker.artifacts(p, case)
    result = json.loads(files["scenario.json"])
    if [e["gas"] for e in result["deployments"]] != [171819, 231713, 123455]:
        raise ValueError("Unexpected deployment prices")
    if [e["address"] for e in result["deployments"]] != list(map(hex, (
        linker.POOL, linker.TOKEN, linker.CLIENT
    ))):
        raise ValueError("Unsynchronized CREATE sites")
    if [r["success"] for r in result["receipts"]] != [False, False, True, True, False, False, False]:
        raise ValueError("Unexpected loan decisions")
    for kind, sizes in [("lender", (566, 548)), ("token", (806, 709)), ("borrower", (318, 194))]:
        init, code = [bytes.fromhex(files[f"{kind}.{part}.hex"]) for part in ("creation", "runtime")]
        suffix = case[0].to_bytes(32, "big") if kind == "borrower" else b""
        if (len(init), len(code)) != sizes or not init.endswith(code + suffix):
            raise ValueError("Inconsistent initcode: " + kind)
        if any(str(list(b)) not in files["LandedFlash.lean"] for b in (init, code)):
            raise ValueError("Missing byte literal in theorem: " + kind)
    for n, paid, ok in [(0, 103531, False), (linker.allowance.MAX, 123815, True)]:
        edge = linker.artifacts(p, (n, 100, 5, [1]))
        info = json.loads(edge["scenario.json"])
        if (info["deployments"][2]["gas"] != paid or info["receipts"][0]["success"] != ok or
                info["receipts"][0]["allowance"] != n):
            raise ValueError("Incorrect zero or unlimited allowance")

    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        linker.generate(folder / "proof", files)
        out = folder / "bundle"
        out.mkdir()
        for key, value in files.items():
            (out / key).write_text(value)
        linker.verify_outputs(out, files)
        for key, value in files.items():
            bad = ("0" if value[0] != "0" else "1") + value[1:]
            (out / key).write_text(bad)
            try:
                linker.verify_outputs(out, files)
            except ValueError:
                pass
            else:
                raise ValueError("Accepted changed artifact: " + key)
            (out / key).write_text(value)
    print("Flash CREATE fixture, word limits, source generation and 8 changed files checked.")


def exercise(folder, proof):
    def check(source, expected=None):
        proc = subprocess.run(["lake", "env", "lean", "--trust=0", "--stdin"], input=source,
                              text=True, capture_output=True, cwd=folder)
        errors = [line for line in proc.stdout.splitlines() if "error:" in line]
        if expected is None:
            good = proc.returncode == 0 and not errors
        else:
            good = proc.returncode != 0 and any(expected in line for line in errors)
        if not good:
            raise ValueError("Unexpected result from Lean\n" + proc.stdout + proc.stderr)

    p = linker.Profile()
    for case in [(0, 100, 5, [1, 0, linker.allowance.MAX]),
                 (linker.allowance.MAX, 100, 5, [100, 100, 0]), (1, 0, 0, [])]:
        check(linker.artifacts(p, case)["LandedFlash.lean"])
    wrong = [(hex(linker.POOL), hex(linker.POOL + 1), "type mismatch"),
             ("(true, ⟨4004, 3, 2001, 4⟩)", "(false, ⟨4004, 3, 2001, 4⟩)", "decide"),
             ("123455", "123454", "decide")]
    for before, after, expected in wrong:
        if before not in proof:
            raise ValueError("Changed test fixture")
        check(proof.replace(before, after, 1), expected)
    print("Kernel checked zero, unlimited and empty histories and rejected three altered claims.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also exercise the Lean kernel")
    args = parser.parse_args()
    suite()
    if args.full:
        case = linker.allowance.inputs(linker.ROOT / "examples/flash/allowance.json")
        work = linker.ROOT / ".work"
        work.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=work) as tmp:
            files = linker.checked(Path(tmp), case)
            exercise(Path(tmp), files["LandedFlash.lean"])


if __name__ == "__main__":
    main()
