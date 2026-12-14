import FormalEVM.Stable.Response
import FormalEVM.Stable.Child

namespace FormalEVM.Stable
open World World.Execution World.Calls
open V1 (Site Packet)
set_option maxRecDepth 14000
set_option maxHeartbeats 700000

namespace Transfer
variable {c : Site} {k : Token.Scope} {s u : DSL.State} {p q : Process}
variable {t : Transfer}

private theorem complete (h : c.Enabled k s p) (pool : p.env.owner.val = 257)
    (mutable : p.env.readOnly = false) :
    Token.MaxGas.Complete c.packet.input (context p.journal (c.child p))
      (project p.journal c.target) := by
  let e := context p.journal (c.child p)
  have caller : e.caller ≠ 0 := by
    change p.env.owner.val ≠ 0
    rw [pool]
    decide
  have decoded := c.packet.decodes h.fits
  have keys := h.covers
  rw [Packet.method] at decoded keys
  split at decoded
  next yes =>
    rw [ite_eq_left yes] at keys
    have member : k (.allowance (Token.arg c.packet.input 4) e.caller) := keys.2.1
    have eq := h.rep _ member
    simp only [Token.Cell.Matches,Token.Cell.key,Token.Cell.slot] at eq
    apply Token.MaxGas.transferFrom decoded _ caller mutable
    rw [eq]
    exact (h.valid.valid.2 _ _).1
  next => exact Token.MaxGas.transfer decoded _ caller mutable

theorem budget (h : c.Enabled k s p) (pool : p.env.owner.val = 257)
    (mutable : p.env.readOnly = false)
    (child : Child s (Token.method c.packet.method).name c.packet.args u) :
    ∃ cost need post, c.Budget p cost need post := by
  obtain ⟨events,spec⟩ := child
  have actual : Token.Admits c.packet.method c.packet.input (context p.journal (c.child p)) s
      ⟨.success 1,events⟩ u := by
    have caller : (context p.journal (c.child p)).caller = 257 := pool
    have mode : (context p.journal (c.child p)).static = false := mutable
    rw [Token.Admits,c.packet.amount_args h.fits,caller,mode]
    exact spec
  obtain ⟨out,next,unique,receipt⟩ := Token.methodCorrect c.packet.method (c.packet.decodes h.fits)
    h.valid (e := context p.journal (c.child p)) p.env.owner.isLt h.rep h.covers
  obtain ⟨rfl,rfl⟩ := (unique _ _).mp actual
  have output : (Token.method c.packet.method).output = .bool := by
    unfold Packet.method
    split <;> rfl
  rw [output] at receipt
  cases receipt with
  | @commit _ _ _ _ post cost need encoded _ _ le run =>
    cases encoded
    have limit : need ≤ Token.MaxGas.reserve := by
      apply Nat.le_of_not_gt
      intro low
      have completed := complete h pool mutable
      unfold Token.MaxGas.Complete at completed
      rw [run,ite_eq_left low] at completed
      exact completed rfl
    refine ⟨cost,need,post,le,limit,?_⟩
    intro gas enough
    rw [run,ite_eq_right (Nat.not_lt_of_ge enough)]

def Verified (t : Transfer) (s : DSL.State) : Prop :=
  ∃ u, Child s (Token.method t.packet.method).name t.packet.args u

/-- The budget includes a cold target, gas withheld by EIP-150 and the
    complete check of the return word and dynamic jump. -/
theorem Valid.funded (v : t.Valid) (installed : image p = code) (cert : t.site.Enabled k s p)
    (pool : p.env.owner.val = 257) (mutable : p.env.readOnly = false)
    (room : p.journal.depth+1 ≤ 1024) (can : t.Verified s) (enough : 37700 ≤ p.env.gas) :
    ∃ a, t.site.Result k s p a ∧ a.exit.success = true ∧ Path (t.atCall p) (t.after p a) ∧
      p.env.gas ≤ (t.after p a).env.gas + 37149 := by
  let site := t.site
  obtain ⟨_,child⟩ := can
  obtain ⟨cost,need,post,receipt⟩ := budget cert pool mutable child
  have limit := receipt.limit
  unfold Token.MaxGas.reserve at limit
  have cheap : t.site.fee p ≤ 2600 := by unfold Site.fee; split <;> decide
  have le := receipt.le
  have affordable : need ≤ t.site.offer p := by
    rw [t.site.forwarded_exact p]
    unfold Site.budget
    omega
  obtain ⟨a,info,path⟩ := v.executed installed (by omega) room cert
  have physical := info.summary.physical
  rw [t.site.entry,localRun] at physical
  change observe _ t.site.target
    (EVM.Storage.run (p.journal.ledger.code t.site.target) t.site.packet.input
      (context p.journal (t.site.child p)) (t.site.offer p)
      (project p.journal t.site.target)) = some a at physical
  rw [cert.installed,receipt.run _ affordable] at physical
  have actual := Option.some.inj physical
  have yes : a.exit.success = true := by rw [←actual]; rfl
  have left : a.gasLeft = t.site.offer p - cost := by rw [←actual]
  have resumed := info.resumeGas
  rw [left] at resumed
  have gas : (resume (t.ticket p) a).env.gas = p.env.gas - (t.site.fee p + cost) := by
    change (resume (t.site.ticket p) a).env.gas = _
    rw [resumed]
    unfold Site.budget
    omega
  have check := v.checked info installed
  simp only [yes,↓reduceIte] at check
  refine ⟨a,info,yes,path.trans (check.path (by omega)),?_⟩
  rw [check.gas]
  omega

theorem gasBound {a : Outcome} (result : t.site.Result k s p a) :
    (t.after p a).env.gas ≤ p.env.gas := by
  change (resume (t.site.ticket p) a).env.gas - 49 ≤ _
  rw [result.resumeGas]
  unfold Site.budget
  omega

theorem Valid.dispatch (v : t.Valid) (installed : image p = code) (cert : t.site.Enabled k s p)
    (pool : p.env.owner.val = 257) (mutable : p.env.readOnly = false)
    (R : Prop) (fund : R → 37700 ≤ p.env.gas ∧ p.journal.depth+1 ≤ 1024 ∧ t.Verified s) :
    (V1.Abort (t.atCall p) ∧ ¬R) ∨
      ∃ a, t.site.Result k s p a ∧ a.exit.success = true ∧ Path (t.atCall p) (t.after p a) ∧
        (R → p.env.gas ≤ (t.after p a).env.gas + 37149) := by
  by_cases ok : R
  · obtain ⟨enough,room,can⟩ := fund ok
    obtain ⟨a,h,yes,path,b⟩ := v.funded installed cert pool mutable room can enough
    exact .inr ⟨a,h,yes,path,fun _ => b⟩
  · rcases v.checkedCall installed cert with fail|⟨a,h,yes,path⟩
    · exact .inl ⟨fail,ok⟩
    · exact .inr ⟨a,h,yes,path,fun x => (ok x).elim⟩

end Transfer

end FormalEVM.Stable
