import Hence.World.Tail
import Hence.World.CodeDirect

/-! A certified graph edge across CALLDATASIZE, PUSH1–32 and JUMPI.
The EVM model pushes the natural length. For nonempty data the jump takes
the same edge after appending arbitrary bytes. No length reaches the successor. -/
namespace Hence.World.Execution.Tail.Nonempty
open Calls

/-- Jump destination of a nonempty-calldata test. Check the entire image for
    valid jump destinations, including PUSH data before the pattern. -/
def target (code : EVM.Bytes) (pc : Nat) : Option Nat :=
  let n := EVM.width (code[pc+1]?.getD 0).toNat
  let dest := EVM.read n (code.drop (pc+2))
  if (code[pc]?.getD 0).toNat = 0x36 ∧ 0 < n ∧ (code[pc+2+n]?.getD 0).toNat = 0x57 ∧
      dest ∈ EVM.jumpdests code then some dest else none

private theorem tick (j : State) {p : Process} {cost : Nat} {cpu : EVM.Frame}
    (move : step p = advance p cost 0 cpu p.journal) :
    eval j p = if p.env.gas < cost ∨ cpu.stack.length > 1024 then
        some ⟨j,.exception,0,p.observations⟩ else eval j (next p cost cpu p.journal) := by
  unfold advance at move
  split
  · rw [ite_eq_left (by omega)] at move
    exact halt move j
  · rw [ite_eq_right (by omega)] at move
    exact eval_next move j

-- Fold the three separate gas and stack checks. The destination's JUMPDEST
-- belongs to the continuation and pays its own gas there.
private theorem budget {α : Type} (gas depth : Nat) (fault success : α) :
    (if gas < 2 ∨ depth + 1 > 1024 then fault
     else if gas - 2 < 3 ∨ depth + 1 + 1 > 1024 then fault
     else if gas - (2 + 3) < 10 ∨ depth > 1024 then fault else success) =
    if gas < 15 ∨ depth + 2 > 1024 then fault else success := by
  repeat' first | rfl | split | omega

private def arrive (p : Process) (dest : Nat) :=
  next p 15 {p.cpu with pc := dest} p.journal

private theorem jump (j : State) {p : Process} {dest : Nat}
    (found : target (image p) p.cpu.pc = some dest) (full : 0 < p.env.data.length) :
    eval j p = if p.env.gas < 15 ∨ p.cpu.stack.length + 2 > 1024 then
        some ⟨j,.exception,0,p.observations⟩ else eval j (arrive p dest) := by
  unfold target at found
  dsimp only at found
  split at found
  · rename_i h
    obtain ⟨size,wide,test,valid⟩ := h
    cases found
    let a : EVM.Frame := ⟨p.cpu.pc+1,p.env.data.length :: p.cpu.stack,p.cpu.memory⟩
    let q := next p 2 a p.journal
    let n := EVM.width (opcode q)
    let d := EVM.read n ((image p).drop (p.cpu.pc+2))
    let b : EVM.Frame := ⟨p.cpu.pc+2+n,d::a.stack,p.cpu.memory⟩
    let r := next q 3 b q.journal
    have first : step p = advance p 2 0 a p.journal := by
      apply step_pure
      simp only [EVM.step,size]
      rfl
    have second : step q = advance q 3 0 b q.journal :=
      Coverage.Direct.push (p := q) wide
    have third : step r = advance r 10 0 {p.cpu with pc := d} r.journal := by
      apply step_pure
      change EVM.step (image p) _ ⟨p.cpu.pc+2+n,d::p.env.data.length::p.cpu.stack,p.cpu.memory⟩ = _
      change ((image p)[p.cpu.pc+2+n]?.getD 0).toNat = 0x57 at test
      change d ∈ EVM.jumpdests (image p) at valid
      simp only [EVM.step,test,ite_eq_right (Nat.ne_of_gt full),ite_eq_left valid]
    rw [tick j first,tick j second,tick j third]
    simp only [arrive,r,q,a,b,next,List.length_cons,Nat.sub_sub]
    rw [budget]
    rfl
  · contradiction

/-- Apply suffix independence at the successor to both executions. Low gas or
    stack overflow at any of the three instructions closes both frames alike. -/
theorem transport (j : State) (bs : EVM.Bytes) {p : Process} {dest : Nat}
    (found : target (image p) p.cpu.pc = some dest) (full : 0 < p.env.data.length)
    (cont : ∀ q : Process, image q = image p → q.env.gas < p.env.gas → q.env.data = p.env.data →
      q.cpu.pc = dest → q.cpu.stack = p.cpu.stack → eval j q = eval j (append q bs)) :
    eval j p = eval j (append p bs) := by
  have more : 0 < (append p bs).env.data.length := by simp only [append,List.length_append]; omega
  rw [jump j found full,jump j (p := append p bs) found more]
  split <;> split
  · rfl
  · contradiction
  · contradiction
  · exact cont (arrive p dest) rfl (by change p.env.gas-15 < p.env.gas; omega) rfl rfl rfl

end Hence.World.Execution.Tail.Nonempty
