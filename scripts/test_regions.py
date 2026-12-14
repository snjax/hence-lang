"""Exercise the generic cursor verifier across and outside a checked suffix."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import regions


def checks():
    yield """import FormalEVM.IR.Checked.Cursor
open FormalEVM EVM IR IR.Checked

def probe (c : Bytes) (dest pc depth value literal last : Nat) : Bool :=
  decide (dest ∈ jumpdests c) && Region.sees c pc [.op 0x5b] &&
  Ops.check c 0 (pc+1) depth [.push value, .dup 1, .pop] &&
  Region.sees c (pc+5) [.lit 2 literal, .op last]
"""
    # The first 5b is PUSH data. The final PUSH2 reads a padded byte.
    data = bytes.fromhex("605b5b600280506155")
    for anchor in (0, 1, 2, 4, len(data)):
        yield f"namespace At{anchor}"
        yield regions.image(data, anchor, chunk=2)
        yield "theorem destinations : jumpdests code = [2] := by decide +kernel"
        for expected, args in (
            ("true", "2 2 0 2 0x5500 0"),
            ("false", "1 2 0 2 0x5500 0"),  # PUSH data as destination
            ("false", "2 1 0 2 0x5500 0"),  # wrong start
            ("false", "2 2 18 2 0x5500 0"),  # stack grows beyond limit
            ("false", "2 2 0 3 0x5500 0"),  # PUSH value
            ("false", "2 2 0 2 0x0055 0"),  # reversed partial word
            ("false", "2 2 0 2 0x5500 1"),  # EOF byte
        ):
            for window in ("", " from regionStart"):
                yield (f"example : probe code {args} = {expected} := by\n"
                       f"  verify_regions destinations{window} using probe")
        yield f"end At{anchor}"
        yield f"namespace Packed{anchor}"
        yield regions.image(data, anchor, chunk=2, packed=True)
        yield f"example : code = At{anchor}.code := by decide +kernel"
        yield f"end Packed{anchor}"
    # Widths must be preserved even when the literal starts with zero.
    data = bytes(512) + bytes.fromhex("0001ff0000")
    yield "namespace Large"
    yield regions.image(data, 0, packed=True)
    yield "example : code = List.replicate 512 0 ++ [0,1,255,0,0] := by decide +kernel"
    yield "end Large"


def main():
    subprocess.run(["lake", "build", "FormalEVM.IR.Checked.Cursor"], cwd=ROOT, check=True)
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "Checks.lean"
        p.write_text("\n".join(checks()))
        subprocess.run(["lake", "env", "lean", str(p)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
