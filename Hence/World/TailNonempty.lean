import Hence.World.TailGraph
import Hence.World.CodeDirect

/-! Certified graph edges for nonempty calldata. The EVM model pushes the
natural length. Appending arbitrary bytes changes neither the destination of
a presence test nor the zero produced by a consecutive ISZERO. -/
namespace Hence.World.Execution.Tail.Nonempty
open Calls

/-- Jump destination of a nonempty-calldata test. Check the entire image for
    valid jump destinations, including PUSH data before the pattern. -/
private def jumpTarget (code : EVM.Bytes) (pc : Nat) : Option Nat :=
  let n := EVM.width (code[pc+1]?.getD 0).toNat
  let dest := EVM.read n (code.drop (pc+2))
  if 0 < n ∧ (code[pc+2+n]?.getD 0).toNat = 0x57 ∧
      dest ∈ EVM.jumpdests code then some dest else none

def target : Graph.Shortcut := fun code pc =>
  if (code[pc]?.getD 0).toNat = 0x36 then
    if (code[pc+1]?.getD 0).toNat = 0x15 then some (pc+2,[0])
    else (jumpTarget code pc).map fun d => (d,[])
  else none

private theorem sizeStep {p : Process} (size : opcode p = 0x36) :
    step p = advance p 2 0
      ⟨p.cpu.pc+1,p.env.data.length :: p.cpu.stack,p.cpu.memory⟩ p.journal := by
  apply step_pure
  unfold opcode at size
  simp only [EVM.step,size]
  rfl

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
    (size : opcode p = 0x36)
    (found : jumpTarget (image p) p.cpu.pc = some dest) (full : 0 < p.env.data.length) :
    eval j p = if p.env.gas < 15 ∨ p.cpu.stack.length + 2 > 1024 then
        some ⟨j,.exception,0,p.observations⟩ else eval j (arrive p dest) := by
  unfold jumpTarget at found
  dsimp only at found
  split at found
  · rename_i h
    obtain ⟨wide,test,valid⟩ := h
    cases found
    let a : EVM.Frame := ⟨p.cpu.pc+1,p.env.data.length :: p.cpu.stack,p.cpu.memory⟩
    let q := next p 2 a p.journal
    let n := EVM.width (opcode q)
    let d := EVM.read n ((image p).drop (p.cpu.pc+2))
    let b : EVM.Frame := ⟨p.cpu.pc+2+n,d::a.stack,p.cpu.memory⟩
    let r := next q 3 b q.journal
    have first : step p = advance p 2 0 a p.journal := sizeStep size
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

private def zeroed (p : Process) :=
  next p 5 ⟨p.cpu.pc+2,0 :: p.cpu.stack,p.cpu.memory⟩ p.journal

private theorem isZero (j : State) {p : Process} (size : opcode p = 0x36)
    (test : ((image p)[p.cpu.pc+1]?.getD 0).toNat = 0x15) (full : 0 < p.env.data.length) :
    eval j p = if p.env.gas < 5 ∨ p.cpu.stack.length + 1 > 1024 then
        some ⟨j,.exception,0,p.observations⟩ else eval j (zeroed p) := by
  let a : EVM.Frame := ⟨p.cpu.pc+1,p.env.data.length :: p.cpu.stack,p.cpu.memory⟩
  let q := next p 2 a p.journal
  have second : step q = advance q 3 0 ⟨p.cpu.pc+2,0 :: p.cpu.stack,p.cpu.memory⟩ q.journal := by
    apply step_pure
    change EVM.step (image p) _ ⟨p.cpu.pc+1,p.env.data.length::p.cpu.stack,p.cpu.memory⟩ = _
    simp only [EVM.step,test,EVM.flag,ite_eq_right (Nat.ne_of_gt full)]
  rw [tick j (sizeStep size),tick j second]
  simp only [zeroed,q,a,next,List.length_cons,Nat.sub_sub]
  repeat' first | rfl | split | omega

/-- Low gas or stack overflow on any instruction closes both frames alike. -/
theorem transport : Graph.Sound target := by
  intro j bs p dest found full cont
  have more : 0 < (append p bs).env.data.length := by simp only [append,List.length_append]; omega
  unfold target at found
  split at found
  · rename_i size
    split at found
    · rename_i test
      cases found
      rw [isZero j size test full,isZero j (p := append p bs) size test more]
      split <;> split
      · rfl
      · contradiction
      · contradiction
      · exact cont (zeroed p) rfl (by change p.env.gas-5 < p.env.gas; omega) rfl rfl rfl
    · obtain ⟨d,hit,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [jump j size hit full,jump j (p := append p bs) size hit more]
      split <;> split
      · rfl
      · contradiction
      · contradiction
      · exact cont (arrive p d) rfl (by change p.env.gas-15 < p.env.gas; omega) rfl rfl rfl
  · contradiction

end Hence.World.Execution.Tail.Nonempty
