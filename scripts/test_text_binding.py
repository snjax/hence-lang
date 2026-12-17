"""Relocate a writer and re-infer effects after changing the EVM instructions."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import lake_build
import storage_suffix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.generate import Image, jumpdests


def fixture(name, *, bits=512, branch=32, header=255, expected=True):
    image = Image()
    image.emit("STOP " * 7)
    image.emit(f"write: DUP1 16 SHL DUP4 8 SHL OR 21 SLOAD {header} AND OR 21 SSTORE")
    image.emit("8 MUL 256 SUB SWAP1 LOAD DUP2 SHR SWAP1 SHL 48 SSTORE")
    image.emit(f"DUP1 {branch} LT @wide JUMPI")
    image.emit("8 MUL 256 SUB SWAP1 LOAD DUP2 SHR SWAP1 SHL 31 SSTORE STOP")
    image.emit("wide: DEST DUP2 LOAD 31 SSTORE")
    image.emit(f"8 MUL {bits} SUB SWAP1 32 ADD LOAD DUP2 SHR SWAP1 SHL 92 SSTORE STOP")
    code = image.link()
    ns = "FormalEVM." + name
    module = storage_suffix.render(ns, code, image.labels["write"], 4)
    setup = f"""
namespace {ns}
open EVM IR.Auto
def code : Bytes := {list(code)}
theorem destinations : EVM.jumpdests code = {jumpdests(code)} := by decide +kernel
"""
    theorem = """have checked : Dynamic.TextLayout.Matches ⟨21,31,92,48⟩ storageEffect 57 13 := by
  apply Dynamic.TextLayout.check (by decide) (by decide)
  intro i e s a b
  rfl"""
    indent = "  " if expected else "    "
    check = "example : True := by\n" + ("" if expected else "  fail_if_success\n")
    check += "\n".join(indent + line for line in theorem.splitlines()) + "\n  trivial\n"
    return setup + module.split("open EVM IR.Auto", 1)[1].rsplit("end " + ns, 1)[0] + check + "end " + ns + "\n"


def main():
    source = "import FormalEVM.IR.Auto.TextLayout\nimport FormalEVM.Proof.Blocks\n"
    source += fixture("BoundedStorage")
    source += fixture("ShiftOff", bits=504, expected=False)
    source += fixture("OffByOne", branch=33, expected=False)
    source += fixture("LoseDecimals", header=252, expected=False)
    lake_build.build("FormalEVM.IR.Auto.TextLayout", "FormalEVM.Proof.Blocks")
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "Text.lean"
        probe.write_text(source)
        lake_build.run(ROOT, "env", "lean", "--trust=0", str(probe), check=True)
    print("Verified relocated text layout and rejected three incorrect writers after lifting their bytes")


if __name__ == "__main__":
    main()
