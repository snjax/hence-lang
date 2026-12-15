"""Recover mutable bool calls, replay linked bytes, and reject invalid variants."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import lift_ack, three_pool


def rejects(code, pc, stack):
    try:
        lift_ack.recover(code, pc, stack)
    except ValueError:
        return
    raise AssertionError(f"accepted malformed CALL at {pc}")


def controls():
    code, labels, _ = three_pool.runtime()
    ret = labels["taken"]
    # Direct CALL has no helper state. A write follows the JUMPI with no DEST.
    direct = bytes.fromhex("5b5f5ffd5af15f51600114163d6020141615600057600435600155")
    for arity in (0, 1, 2, 3, 7):
        window = [32, 0, 4+32*arity, 28, 0, None]
        for prefix in ([], [123, None]):
            hint = lift_ack.recover(direct, 4, prefix + window)
            assert hint.mode == ".direct" and hint.popped == 6
            assert hint.ret == 21 and hint.reject == 0
        rejects(direct, 4, window[1:])
        rejects(direct, 4, window[:-2] + [1, None])
    for pos in range(21):
        changed = bytearray(direct)
        changed[pos] ^= 1
        rejects(changed, 4, window)
    tests = []
    for name, size in (("lp", 68), ("pull", 100), ("pay", 68)):
        pc = code.index(bytes.fromhex("5af1"), labels[name])
        stack = [ret] + ([None] if name != "lp" else []) + [32, 0, size, 28, 0, None]
        hint = lift_ack.recover(code, pc, stack)
        assert hint.popped == len(stack) and hint.ret == ret
        assert hint.truth == labels["truth"] and hint.reject == labels["reject"]
        assert hint.coin == (None if name == "lp" else labels["coinReply"])
        assert hint.via == (name == "pay")
        rejects(code, pc, stack[1:])
        rejects(code, pc, [ret+1] + stack[1:])
        rejects(code, pc, stack[:-2] + [1, None])
        rejects(code, pc, stack[:-4] + [size-1] + stack[-3:])
        rejects(code, pc, stack[:-3] + [0] + stack[-2:])
        rejects(code[:hint.truth+17], pc, stack)
        for pos in (pc, pc+1, pc+2, hint.truth+3, hint.truth+11, hint.truth+17, hint.reject+3):
            changed = bytearray(code)
            changed[pos] ^= 1
            rejects(changed, pc, stack)
        if hint.coin is not None:
            for pos in (hint.coin+5, hint.coin+7, hint.coin+10, hint.coin+15):
                changed = bytearray(code)
                changed[pos] ^= 1
                rejects(changed, pc, stack)
        # A return address pointing into PUSH data must never pass as a label.
        false_dest = next(i+1 for i, op in enumerate(code[:-1]) if
                          code[i+1] == 0x5b and
                          i+1 not in lift_ack.jumpdests(code))
        rejects(code, pc, [false_dest] + stack[1:])

        def test(mode, image, approved):
            tests.append(f"""
example : Token.check {mode} {image} (jumpdests code) {pc} {hint.reject} {ret} = {approved} := by
  rw [destinations]
  simp only [Token.check,Ack.check,Ack.layout,{"coinCheck," if mode != ".strict" else ""}wordCheck,IR.Auto.Offset.test_eq]
  decide +kernel
""")

        test(hint.mode, "code", "true")
        test(f"(.optional {hint.truth})" if name == "lp" else ".strict", "code", "false")
        # Mutate immediates only. The original jump destination set stays valid.
        test(hint.mode, f"(code.set {hint.truth+11} 2)", "false")
        test(hint.mode, f"(code.set {hint.truth+3} 31)", "false")

    return """import FormalEVM.ThreePool.Code
import FormalEVM.IR.Auto.Offset
import FormalEVM.IR.Auto.Remote.TokenFold

namespace FormalEVM.ThreePool
open EVM World World.Execution World.Execution.AbiCall IR.Auto.FrameProof.Remote DSL.Fixed
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000
""" + "".join(tests) + """
def compact : EVM.Bytes := [91,95,95,253,90,241,95,81,96,1,20,22,61,96,32,20,22,21,96,0,87,96,4,53,96,1,85]
def acceptsCompact (c : EVM.Bytes) (ret : Nat) := Token.check .direct c (jumpdests c) 4 0 ret
example : acceptsCompact compact 21 = true := by decide +kernel
example : acceptsCompact compact 0 = false := by decide +kernel
example : acceptsCompact (compact.set 14 31) 21 = false := by decide +kernel
example : acceptsCompact (compact.set 11 23) 21 = false := by decide +kernel
example : acceptsCompact (compact.set 9 2) 21 = false := by decide +kernel

def ack (mode : Ack) (out : EVM.Bytes) := mode.allowed (.returned out)
example (ex : World.Exit) : Ack.direct.allowed ex = Ack.strict.allowed ex := rfl
example (ex : World.Exit) : Ack.direct.price ex = 41 := rfl
example : ack .strict (write 32 1) = true := by decide +kernel
example : ack .strict [] = false := by decide +kernel
example : ack (.optional 1) [] = true := by decide +kernel
example : Ack.allowed (.optional 1) (.reverted []) = false := by decide +kernel
example : Ack.allowed (.shared 1 2) (.reverted (write 32 1)) = false := by decide +kernel
example : ack (.optional 1) (write 32 0) = false := by decide +kernel
example : ack (.shared 1 2) (write 32 2) = false := by decide +kernel
example : ack (.optional 1) (write 32 1 ++ [0]) = false := by decide +kernel
example : ack .strict [1] = false := by decide +kernel
example : Token.decode (.returned (write 32 0)) = .returned [0] := by decide +kernel
example : Token.decode (.returned (write 32 2)) = .malformed := by decide +kernel
example : Ack.price .strict (.returned (write 32 1)) = 71 := by decide +kernel
example : Ack.price (.optional 1) (.returned []) = 46 := by decide +kernel
example : Ack.price (.shared 1 2) (.returned (write 32 1)) = 114 := by decide +kernel

def header : Header := ⟨"settle",[.scalar .address,.vector .bool 2],[.scalar .bool],false⟩
def req : Request := ⟨20,header,[30,0,1]⟩
example : Token.valid req = true := by decide +kernel
example : Token.valid {req with target := 2^160} = false := by decide +kernel
example : Token.valid {req with args := [30,0,2]} = false := by decide +kernel
example : Token.valid {req with args := [2^160,0,1]} = false := by decide +kernel
example : Token.valid {req with args := [30,0]} = false := by decide +kernel
example : Token.valid {req with method := {header with view := true}} = false := by decide +kernel
example : Token.valid {req with method := {header with outputs := [.scalar .uint]}} = false :=
  by decide +kernel
example : Token.stack req .strict 8 [] ≠ Token.stack req (.optional 1) 8 [] := by decide +kernel
example : Token.stack req .strict 8 [] ≠ [20,0,28,68,0,32,8] := by decide +kernel
example : Token.words req [42] ≠ Token.words {req with args := [30,1,0]} [42] := by
  intro h
  have lane := congrArg (List.drop 1) h
  exact (by decide : ([30,0,1,42] : List Nat) ≠ [30,1,0,42]) lane
#print axioms Token.Site.fold
#print axioms Token.resume_eq
end FormalEVM.ThreePool
"""


def main():
    source = controls()
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        f = Path(tmp) / "TokenControls.lean"
        f.write_text(source)
        subprocess.run(["lean", "--trust=0", f], check=True, cwd=ROOT,
                       env=dict(os.environ, LEAN_PATH=str(ROOT / ".lake/build/lib/lean")))
    print("Checked direct and shared mutable CALL helpers, ABI and malformed replies.")


if __name__ == "__main__":
    main()
