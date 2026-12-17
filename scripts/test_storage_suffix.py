"""Exercise automatically inferred storage effects away from the LP contract."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import lake_build
import storage_suffix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.generate import Image, jumpdests


def fixture(name, asm, width, shift, corrupt=None):
    image = Image()
    image.emit("STOP " * shift + "entry: " + asm)
    code = image.link()
    start = image.labels["entry"]
    stem = "FormalEVM." + name
    text = storage_suffix.render(stem, code, start, width)
    if corrupt:
        # Independently change one slot in the proposed effect. The local
        # opcode proofs must still pass, and composition must fail.
        before, after = corrupt
        assert before in text
        text = text.replace(before, after, 1)
        head, check = text.split("theorem writes : ")
        prop, body = check.split(" := by\n")
        body = body.split("\nend ")[0]
        text = head + "example : True := by\n  fail_if_success\n    have forged : " + prop + " := by\n"
        text += "\n".join("    " + s for s in body.splitlines()) + "\n  trivial\nend " + stem + "\n"
    prefix = f"""
namespace {stem}
open EVM
def code : Bytes := {list(code)}
theorem destinations : EVM.jumpdests code = {jumpdests(code)} := by decide +kernel
end {stem}
"""
    return prefix + text[text.index("namespace " + stem):]


def main():
    source = "import FormalEVM.IR.Auto.Writer\nimport FormalEVM.Proof.Blocks\n"
    source += fixture("RootWrite", "4 LOAD 12 SSTORE STOP", 0, 0)
    source += fixture("WriteAlias", "DUP2 SLOAD ADD DUP2 SSTORE DUP1 SLOAD 31 SSTORE STOP", 2, 10)
    branch = "DUP1 @wide JUMPI 12 SSTORE STOP wide: DEST 4 SSTORE 7 8 SSTORE STOP"
    source += fixture("BeforeWrite", branch, 1, 258)
    source += fixture("WrongStore", branch, 1, 3, (".store e 12 ", ".store e 13 "))
    source += fixture("WrongGuard", branch, 1, 3, ("max 2301 ", "max 2300 "))
    source += fixture("WrongCharge", branch, 1, 3, ("⟨IR.Region.price ", "⟨1 + IR.Region.price "))
    for asm, width, reason in [
        ("STOP", 0, "before first SSTORE"),
        ("SSTORE STOP", 1, "underflow"),
        ("DEST @entry JUMP", 0, "cyclic"),
        ("STATICCALL STOP", 0, "unsupported effect"),
        ("1 1 SSTORE", 0, "invalid or cyclic"),
    ]:
        try:
            fixture("Fail", asm, width, 0)
        except ValueError as error:
            assert reason in str(error), error
        else:
            raise AssertionError(f"unexpected writer for {asm}")
    lake_build.build("FormalEVM.Proof.Blocks", "FormalEVM.IR.Auto.Writer")
    with TemporaryDirectory() as directory:
        probe = Path(directory) / "Writer.lean"
        probe.write_text(source)
        lake_build.run(ROOT, "env", "lean", "--trust=0", str(probe), check=True)
    print("Checked single, aliased and branched writers and rejected eight invalid proposals")


if __name__ == "__main__":
    main()
