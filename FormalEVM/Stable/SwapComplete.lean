import FormalEVM.Stable.SwapReceipt
import FormalEVM.V1.Complete

namespace FormalEVM.Stable.Trade
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {k : Scopes} {z : System} {j : State} {f : Frame} {d : Route} {r v g dl : Nat}
  {tail : List Nat}

/-- Pricing gas is independent of the budget. A successful pair of DSL
    transfers and enough room for the child frames force a return. -/
def Sufficient (z : System) (d : Route) (j : State) (f : Frame) (v g : Nat) :=
  j.depth + 1 ≤ 1024 ∧ setupCost d + 45 + g + 123090 ≤ f.gas ∧
    ∃ u w, Transfers z d f v u w

def Settles (k : Scopes) (z : System) (d : Route) (j : State) (f : Frame)
    (v g dl : Nat) (tail : List Nat) :=
  (V1.Job.Rollback j f ∧ ¬ Sufficient z d j f v g) ∨
  ∃ out, run j f = some out ∧ Receipt k z d (stage j f d z.pool v g dl tail) v
    (mem d z.pool (dx f) v dl tail) out

inductive WriteSpec (d : Route) (k : Scopes) (z : System) (j : State) (f : Frame) : Prop
  | denied (bad : ¬ Allowed d z.pool f)
      (spec : DSL.Examples.Stable.admits d.name (message f z.pool) [] {result := .failure .empty} z.pool)
      (exec : Rejects j f)
  | readonly (ok : Allowed d z.pool f) (ro : f.readOnly = true)
      (spec : DSL.Examples.Stable.admits d.name (message f z.pool) []
        {result := .failure .staticViolation} z.pool)
      (exec : run j f = some ⟨j,.exception,0,[]⟩)
  | execute (other : f.sender.val ≠ 257) (rw : f.readOnly = false)
      (r v g dl : Nat) (tail : List Nat)
      (price : Priced d z.pool (dx f) (minimum f) r v)
      (path : ∀ gas, Reach j {f with gas} (setupCost d + 45 + g)
        (stage j {f with gas} d z.pool v g dl tail))
      (exec : ∀ gas, Settles k z d j {f with gas} v g dl tail)

theorem settle (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (other : f.sender.val ≠ 257) (rw : f.readOnly = false)
    (price : Priced d z.pool (dx f) (minimum f) r v)
    (lead : Reach j f (setupCost d + 45 + g) (stage j f d z.pool v g dl tail)) :
    Settles k z d j f v g dl tail := by
  by_cases low : f.gas < setupCost d + 45 + g
  · refine .inl ⟨⟨.exception,0,[],.inl ⟨rfl,rfl⟩,?_⟩,fun a => ?_⟩
    · rw [run,loc.native]; exact lead.low low
    · have := a.2.1; omega
  let p := stage j f d z.pool v g dl tail
  have path := lead.path (Nat.le_of_not_gt low)
  rcases resolve (p := p) (d := d) (r := r) (v := v) (dl := dl) (tail := tail)
      (stageLinked h f d v g dl tail) ⟨loc.owner,loc.target⟩ scope other rw price rfl j with
    ⟨⟨e,left,seen,why,abort⟩,bad⟩|⟨out,done,ok⟩
  · refine .inl ⟨⟨e,left,seen,why,run_of_path loc.native path (abort j)⟩,?_⟩
    rintro ⟨room,gas,children⟩
    apply bad
    exact ⟨room,by rw [lead.gas]; omega,children⟩
  · exact .inr ⟨out,run_of_path loc.native path done,ok⟩

theorem readonly (h : Linked k j z) (loc : AtPool f) (ro : f.readOnly = true)
    (lead : Reach j f (setupCost d + 45 + g) (stage j f d z.pool v g dl tail)) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  by_cases low : f.gas < setupCost d + 45 + g
  · rw [run,loc.native]; exact lead.low low
  let p := stage j f d z.pool v g dl tail
  have stop := step_tstore_static (p := p) (k := 0) (v := 1) (stack := []) (by
    rw [opcode,show image p = code from h.image (f := f) loc]; rfl) rfl ro
  exact run_of_path loc.native (lead.path (Nat.le_of_not_gt low)) (halt stop j)

theorem certified (h : Linked k j z) (loc : AtPool f) (scope : Tracked k f.sender.val)
    (free : Free j f) (dec : Decodes (swap d) (Pure.input f)) : WriteSpec d k z j f := by
  rcases entered h loc free dec with ⟨bad,exec⟩|⟨r,v,g,dl,tail,other,price,path⟩
  · exact .denied bad (denied dec (h.rep loc) h.valid.valid bad) exec
  cases rw : f.readOnly with
  | true =>
    have ok : Allowed d z.pool f := ⟨other,r,v,price⟩
    exact .readonly ok rw (staticSpec dec (h.rep loc) h.valid.valid ok rw)
      (readonly h loc rw (path f.gas))
  | false =>
    refine .execute other rw r v g dl tail price path ?_
    intro gas
    exact settle (f := {f with gas}) h ⟨loc.owner,loc.target⟩ scope other rw price (path gas)

end FormalEVM.Stable.Trade
