"""Require the unchanged byte-execution lemmas to reject faulty test images."""
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "token"


def reject(script, labels, directory):
    lines = script.splitlines()
    starts = {next(i for i, line in enumerate(lines, 1)
                   if line.startswith(f"theorem {label} ")): label for label in labels}
    expected = {next(i for i in range(start, len(lines)+1) if "by rfl" in lines[i-1]): label
                for start, label in starts.items()}
    test = directory / "Rejected.lean"
    test.write_text(script)
    run = subprocess.run(["lean", "-j2", "-s", "65536", str(test)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    errors = re.findall(r"Rejected.lean:(\d+):\d+: error[^\n]*", run.stdout)
    if (run.returncode != 1 or run.stdout.count("Tactic `rfl` failed") != len(labels) or
            set(map(int, errors)) != set(expected) or
            any(term in run.stdout for term in ["sorry", "timeout", "deep recursion", "heartbeat"])):
        raise AssertionError(run.stdout[:2500])
    print("Lean rejected altered execution in", ", ".join(expected.values()))


def check(directory):
    # Rebuild the appended runtime, so the CODECOPY certificate still holds.
    def malformed(init, runtime):
        init[101:] = runtime
        script = (HERE / "VM.lean").read_text()
        for name, data in [("creation", init), ("runtime", runtime)]:
            path = directory / f"{name}.hex"
            path.write_text("0x" + data.hex())
            script = script.replace(f"dispatch/erc20.{name}.hex", str(path))
        return script + (HERE / "Raw.lean").read_text().removeprefix("import token.VM")

    runtime = bytearray.fromhex((ROOT / "dispatch/erc20.runtime.hex").read_text().strip()[2:])
    init = bytearray.fromhex((ROOT / "dispatch/erc20.creation.hex").read_text().strip()[2:])
    if init[101:] != runtime:
        raise ValueError("unexpected init image")
    # A change to the common suffix must invalidate both entry points.
    altered = runtime.copy()
    if altered[0x3B3] != 1:
        raise ValueError("unexpected credit operation")
    altered[0x3B3] = 3
    reject(malformed(init.copy(), altered), ["transfer_raw", "from_raw"], directory)

    edits = [
        ("deploy_raw", init, 0x12, 0, 1),             # initial storage amount
        ("decimals_raw", runtime, 0x337, 18, 17),    # return value
        ("approve_raw", runtime, 0x1EC, 0x8C, 0x8D),  # event topic
        ("from_raw", runtime, 0x281, 3, 1),          # allowance operation
    ]
    for label, image, offset, old, new in edits:
        if image[offset] != old:
            raise ValueError(f"unexpected opcode or immediate in {label}")
        image[offset] = new
    reject(malformed(init, runtime), [edit[0] for edit in edits], directory)

    guard = bytearray.fromhex((HERE / "creation.hex").read_text().strip()[2:])
    if guard[0] != 0x34:
        raise ValueError("unexpected constructor guard")
    guard[0] = 0x33
    path = directory / "strict.hex"
    path.write_text("0x" + guard.hex())
    script = (HERE / "Deploy.lean").read_text().split("theorem constructor ")[0]
    reject(script.replace("token/creation.hex", str(path)) + "\nend Fixed.Strict\n", ["raw"], directory)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as tmp:
        check(Path(tmp))
