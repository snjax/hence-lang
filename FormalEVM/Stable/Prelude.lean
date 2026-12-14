import FormalEVM.Stable.RouteEntry
import FormalEVM.Stable.Reserves
import FormalEVM.Stable.Revert

namespace FormalEVM.Stable.Setup
open World World.Execution World.Calls DSL.Examples.Stable
set_option maxRecDepth 12000

def Good (f : Frame) := f.sender.val ≠ 257 ∧
  0 < arg (Pure.input f) 4 ∧ 0 < arg (Pure.input f) 36

instance (f : Frame) : Decidable (Good f) := by
  unfold Good
  infer_instance

def bad (f : Frame) := EVM.flag (arg (Pure.input f) 36 = 0) |||
  EVM.flag (arg (Pure.input f) 4 = 0)

def dest (f : Frame) :=
  if EVM.flag (f.owner.val = f.sender.val) ||| bad f = 0 then 565 else 54

private theorem iszero (p : Prop) [Decidable p] : EVM.flag p = 0 ↔ ¬p := by
  by_cases h : p <;> simp [EVM.flag,h]

theorem decision {f : Frame} (owner : f.owner.val = 257) :
    dest f = if Good f then 565 else 54 := by
  unfold dest bad Good
  simp only [Nat.or_eq_zero_iff,iszero,owner]
  split <;> split <;> first | rfl | omega

def checked (p : Process) (d : Route) :=
  next p 45 ⟨dest p.env,[d.input,d.output,d.third],[]⟩ p.journal

theorem check {p : Process} {d : Route} (installed : image p = code)
    (cpu : p.cpu = selected d) : Straight p 45 (checked p d) := by
  let a : EVM.Frame := ⟨559,[p.env.sender.val,bad p.env,d.input,d.output,d.third],[]⟩
  let q := next p 24 a p.journal
  let b : EVM.Frame := ⟨560,[p.env.owner.val,p.env.sender.val,bad p.env,d.input,d.output,d.third],[]⟩
  let r := next q 2 b q.journal
  have pq : Straight p 24 q := by
    apply Straight.unchanged
    rw [installed,cpu]
    exact nonzero _ _ _ _ _ _
  have addr := step_address (p := q) (by rw [opcode,show image q = code from installed]; rfl)
  have qr : Straight q 2 r := Straight.single addr (by decide) (show 6 ≤ 1024 by decide)
  have last : Straight r 19
      (next r 19 ⟨dest p.env,[d.input,d.output,d.third],[]⟩ r.journal) := by
    apply Straight.unchanged
    rw [show image r = code from installed]
    exact distinct _ _ _ _ _ _ _ _ _
  simpa only [checked,q,r,next,Nat.sub_sub] using (pq.trans qr).trans last

end FormalEVM.Stable.Setup
