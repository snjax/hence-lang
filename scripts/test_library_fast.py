"""Replay an independent four-method library and test the bytecode proof itself."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify


# These four selectors require a multiplier and put the checked division
# in the fallthrough arm. PoolMath uses a shift and a plain average there.
SOURCE = """contract Accounting {
  external pure mint(x: Nat, y: Nat) = x + y
  external pure burn(x: Nat, y: Nat) = x - y
  external pure factor(x: Nat, y: Nat) = x / y
  external pure surplus(x: Nat, y: Nat) = x - y
}
"""


def witnesses(folder):
    """Exhibit concrete outputs distinguishing each altered step."""
    rt = bytes.fromhex((folder / "runtime.hex").read_text())
    rows = json.loads((folder / "meter.json").read_text())["methods"]
    edits = [(34, 0x18, 0x17, "mint", 3, 0, 10),   # XOR selector postcheck
             (52, 0x83, 0x82, "burn", 3, 0, 4),    # DUP4 stack allocation
             (70, 0x03, 0x01, "surplus", 3, 0, 4), # SUB arithmetic
             (88, 0x15, 0x19, "factor", 3, 0, 2),  # ISZERO divisor check
             (91, 0x17, 0x18, "factor", 0, 1, None)]  # both refusal flags set
    lines = ["import FormalEVM.EVM.Machine", "open FormalEVM.EVM",
             "set_option maxRecDepth 9000", "set_option maxHeartbeats 5000000",
             f"def original : Bytes := {list(rt)}"]
    for pc, before, after, name, y, value, result in edits:
        assert rt[pc] == before
        row = rows[name]
        if result is not None:
            expected = f".done false (write 32 {result}) {200 - row['successFrame']}"
        else:
            expected = f".done true [] {200 - row['revertFrame']}"
        lines += [f"def i{pc} : Input := ⟨write 4 {row['selector']} ++ write 32 7 ++ write 32 {y}, {value}⟩",
                  f"example : run original i{pc} 200 = {expected} ∧",
                  f"    run (original.set {pc} {after}) i{pc} 200 ≠ {expected} := by decide +kernel"]
    path = folder / "Witness.lean"
    path.write_text("\n".join(lines) + "\n")
    subprocess.run(["lean", "--trust=0", f"--root={folder}", path], cwd=verify.ROOT,
                   env=verify.environment(folder), check=True)
    print(f"Lean distinguished {len(edits)} same-price opcode substitutions")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks")
    verify.WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=verify.WORK) as tmp:
        folder = Path(tmp)
        source = folder / "Accounting.fem"
        source.write_text(SOURCE)
        subprocess.run([sys.executable, "scripts/library.py", source, "--fast", "--output", folder],
                       cwd=verify.ROOT, check=True)
        meter = json.loads((folder / "meter.json").read_text())
        assert meter["routing"] == {"multiplier": 20, "mask": 48, "refusal": [128, 128, 128, 119]}
        assert all(m["revertFrame"] == m["successFrame"] - 7 for m in meter["methods"].values())
        witnesses(folder)


if __name__ == "__main__":
    main()
