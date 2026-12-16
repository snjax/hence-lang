"""Negative controls for internal kernel lifting and both World call modes."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import generate, lift, lift_kernel, three_math, three_pool


def refuses(fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except ValueError:
        return
    raise AssertionError("unexpected successful discovery")


def controls():
    rt, labels, _ = three_pool.runtime()
    entry, live, up, bad = lift_kernel.amplification(rt)
    assert (entry, live, up, bad) == tuple(labels[k] for k in ("ramp", "ramp.live", "ramp.up", "reject"))
    table = {entry: ("amplifier", 5)}
    view, action = labels["A.body"], labels["stop_ramp_A.body"]
    assert ".invoke amplifier " in lift.trace(rt, view, query=True, kernels=table)
    assert ".invoke amplifier " in lift.trace(rt, action, effects=True, kernels=table)

    # Decode each checked binary operation from a complete action. Include
    # both jump widths, underflow, truncated guards and a changed failure arm.
    for name, guard in lift.ARITHMETIC:
        for reject in (32, 256):
            width = (reject.bit_length() + 7) // 8
            branch = bytes([0x5f+width]) + reject.to_bytes(width, "big") + b"\x57"
            prefix = lift.ACQUIRE + bytes.fromhex("5f5f")
            ok = (prefix + guard + branch + lift.RELEASE).ljust(reject, b"\0") + lift.REJECT
            assert f"(.calc .{name} {reject} .done)" in lift.trace(ok, 0, effects=True, arithmetic=True)
            assert lift.calculation(ok[:-1], len(prefix)) is None
            assert lift.calculation(ok[:len(prefix)+len(guard)], len(prefix)) is None
            assert lift.calculation(ok[:len(prefix)] + b"\0" + ok[len(prefix)+1:], len(prefix)) is None
            # A checked query exits with a word, never a release or a write.
            read = (b"\x5f\x5f" + guard + branch + lift.SIZED_RETURN).ljust(reject, b"\0") + lift.REJECT
            proof = lift.trace(read, 0, query=True, arithmetic=True)
            assert f"(.calc .{name} {reject} .word)" in proof
            refuses(lift.trace, ok, 0, query=True, arithmetic=True)
            refuses(lift.trace, read, 0, arithmetic=True)
            refuses(lift.trace, read[:-1], 0, query=True, arithmetic=True)
            refuses(lift.trace, ok, 0, effects=True, arithmetic=True, fuel=2)
            refuses(lift.trace, ok[:4] + b"\x5b" + ok[5:], 0, effects=True, arithmetic=True)
    calculation = lift.trace(rt, labels["ramp_A.body"], effects=True, kernels=table, arithmetic=True)
    assert calculation.count(".calc .mul ") == calculation.count(".calc .add ") == 2

    # Repeated calls to one subroutine must preserve earlier stack results.
    twice = bytes.fromhex("60065f6015565b600d5f6015565b015f5260205ff35b")
    two = lift.trace(twice, 0, query=True, kernels={21: ("one", 1)})
    assert two.count(".invoke one ") == 2
    refuses(lift.trace, rt, view, effects=True, query=True, kernels=table)
    refuses(lift.trace, rt, view, kernels=table)
    refuses(lift.trace, rt, entry, query=True, kernels=table)
    refuses(lift.trace, bytes.fromhex("336004565b"), 0, query=True, kernels={4: ("one", 0)})
    refuses(lift.trace, bytes.fromhex("60025f6006565b"), 0, query=True, kernels={6: ("one", 1)})
    refuses(lift.trace, bytes.fromhex("5b60006006565b"), 0, query=True, kernels={6: ("one", 0)}, fuel=20)
    refuses(lift_kernel.amplification, rt[:entry])
    refuses(lift_kernel.amplification, rt + rt)
    altered = bytearray(rt)
    altered[entry + 2] ^= 1
    refuses(lift_kernel.amplification, altered)

    # An internal mutation keeps the entry, labels, caller and discovery data
    # intact. It must still invalidate the original proof on the full image.
    altered = bytearray(rt)
    changed = up + 4
    altered[changed] ^= 1
    assert lift_kernel.amplification(altered) == (entry, live, up, bad)
    assert lift.trace(rt, view, query=True, kernels=table) == lift.trace(
        altered, view, query=True, kernels=table)

    inv, out = lift_kernel.solvers(rt, updates=True)
    assert (inv.pc, inv.start, out.pc, inv.reject) == tuple(
        labels[k] for k in ("getD", "getD.init", "solveY", "reject"))
    for reject in (0, 15, 257):
        # Recover JUMPI destinations from PUSH0, PUSH1 and PUSH2 respectively.
        pair = generate.Image()
        pair.emit("0 " * reject + "reject: DEST 0 0 REVERT")
        three_math.emit_y(pair)
        three_math.emit_d(pair)
        d, y = lift_kernel.solvers(pair.link())
        assert (d.pc, d.start, y.pc, d.reject) == (
            pair.labels["getD"], pair.labels["getD.init"], pair.labels["solveY"], reject)
    refuses(lift_kernel.solvers, rt[:out.pc])
    refuses(lift_kernel.solvers, rt + rt)
    for pc in (inv.pc, inv.start, out.pc):
        refuses(lift_kernel.solvers, rt[:pc] + b"\x00" + rt[pc+1:])

    # A changed opcode *inside* each loop passes discovery. The checked
    # adapter still refuses the new image at the call boundary.
    for tag in ("getD.loop", "solveY.loop"):
        off = labels[tag] + 1
        assert lift_kernel.solvers(rt[:off] + b"\x00" + rt[off+1:], updates=True) == (inv, out)

    # These concrete mutation checks exercise full 8KiB byte arrays. The
    # published theorems use the verified region checks in ThreePool.Solvers.
    return f"""import FormalEVM.ThreePool.Kernels
import FormalEVM.ThreePool.Math.Kernel
namespace FormalEVM.ThreePool
open EVM IR.Auto.FrameProof
set_option maxRecDepth 64000
set_option maxHeartbeats 6500000

namespace TestKernels
{inv.declaration()}

{out.declaration()}

example (x y z a : Nat) :
    invariantD.apply [x,y,z,a] = DSL.ThreePool.Math.getD ⟨x,y,z⟩ a := by rfl
example (x z a d : Nat) :
    solveY.apply [x,z,a,d] = DSL.ThreePool.Math.solveY x z a d := by rfl
example : invariantD.check (code.set {labels["getD.loop"]+1} 0) (jumpdests code) {inv.pc} {up} = false := by
  native_decide
example : solveY.check (code.set {labels["solveY.loop"]+1} 0) (jumpdests code) {out.pc} {up} = false := by
  native_decide
end TestKernels

def mutated := code.set {changed} {altered[changed]}

example : amplifier.check code (jumpdests code) {entry} {up} = true := by
  native_decide
example : amplifier.check mutated (jumpdests code) {entry} {up} = false := by
  native_decide
example : amplifier.check code (jumpdests code) ({entry}+1) {up} = false := by
  native_decide
example : amplifier.check code (jumpdests code) {entry} ({up}+1) = false := by
  native_decide

-- The output destination is a JUMPDEST, but the actual stacked word differs.
example : ¬ amplifier.eval {up} [1,2,3,4,5,{live}] True (fun _ => True) := by
  intro h
  exact (by decide : {live} ≠ {up}) (by simpa [amplifier] using h.1)

-- Even a permissive continuation cannot excuse a dirty argument.
example : ¬ amplifier.eval {up} [modulus,2,3,4,5,{up}] True (fun _ => True) := by
  intro h
  exact Nat.lt_irrefl modulus (h.2.2.1 modulus (by simp [amplifier]))

#print axioms amplification
#print axioms freeze
end FormalEVM.ThreePool
"""


def main():
    src = controls()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        f = Path(tmp) / "ChangedKernel.lean"
        f.write_text(src)
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")))
    print("Checked repeated calls, malformed discoveries, wrong jumps, changed code and stack widths.")


if __name__ == "__main__":
    main()
