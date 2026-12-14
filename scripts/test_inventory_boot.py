"""Exercise constructor relocation through the kernel, including rejected layouts."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from inventory_boot import creation

ROOT = Path(__file__).resolve().parents[1]
ARM = bytes.fromhex("5b5f5ffd")


def controls():
    yield """import FormalEVM.Proof.Inventory.BootFlexible
namespace FormalEVM.Proof.Inventory.Boot.Test
open EVM DSL.Inventory
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
#print axioms Flexible.runFresh
"""
    # Without widening the jump this layout puts the runtime at 255.
    # Widening that jump also forces the CODECOPY source to widen.
    wide = [1 << 255] * 6 + [1 << 176]
    cases = [
        ("Legacy", [0, 2], b"", None, 9, True),
        ("Short", [7], b"", 0, 4, True),
        ("Exactly255", [], bytes(242), 242, 4, True),
        ("Over255", [], bytes(243), 243, 5, True),
        ("BothWide", wide, b"\x00", 1, 5, True),
        ("InsidePush", [], b"\x63", 1, 4, False),
    ]
    for name, values, lead, reject, head, valid in cases:
        slots = {f"k{i}": i for i in range(len(values))}
        plan = dict(slots=list(slots), initial=list(zip(slots, values)))
        rt = lead + ARM
        code = creation(plan, slots, rt, reject=reject)
        if reject is not None:
            source = len(code) - len(rt)
            assert code[1] == 0x5f + head - 3
            assert int.from_bytes(code[2:head-1], "big") == source + reject
            if name == "BothWide":
                assert source == 257
        else:
            assert code.hex() == "34156008575f5ffd5b600260015560048060175f395ff35b5f5ffd"
        initial = ", ".join(f'("{k}",{n})' for k, n in plan["initial"])
        keys = "".join(f'if _s = "{k}" then {v} else ' for k, v in slots.items())
        yield f"""namespace {name}
def slot (_s : String) := {keys}0
def d : Scheme := ⟨"",[],[{initial}],[]⟩
def rt : Bytes := {list(rt)}
def c : Bytes := {list(code)}
example : Flexible.checked d slot c rt = {str(valid).lower()} := by decide +kernel
"""
        if valid:
            yield """example : Flexible.checked d slot (c.set 2 0) rt = false := by decide +kernel
example : Flexible.checked d slot c [0] = false := by decide +kernel
"""
        yield f"end {name}"
    yield "end FormalEVM.Proof.Inventory.Boot.Test"


if __name__ == "__main__":
    subprocess.run(["lake", "build", "FormalEVM.Proof.Inventory.BootFlexible"], cwd=ROOT, check=True)
    with TemporaryDirectory() as folder:
        src = Path(folder) / "BootControls.lean"
        src.write_text("\n".join(controls()) + "\n")
        subprocess.run(["lake", "env", "lean", "--trust=0", src], cwd=ROOT, check=True)
