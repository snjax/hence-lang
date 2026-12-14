import FormalEVM.Stable.SwapEntry
import FormalEVM.Stable.SwapCalls

namespace FormalEVM.Stable.Trade
open World World.Execution DSL.Examples.Stable
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

def Transfers (z : System) (d : Route) (f : Frame) (v : Nat) (u w : DSL.State) :=
  Child (z.tokens d.input) "transferFrom" [f.sender.val,257,dx f] u ∧
  Child (z.tokens d.output) "transfer" [f.sender.val,Setup.output d z.pool v] w

def Funded (z : System) (d : Route) (p : Process) (v : Nat) :=
  p.journal.depth + 1 ≤ 1024 ∧ 123090 ≤ p.env.gas ∧ ∃ u w, Transfers z d p.env v u w

def Paid (k : Scopes) (z : System) (d : Route) (p q : Process) (v : Nat) (m : EVM.Bytes) :=
  Batch.SwapPaid (k d.input) (k d.output) (z.tokens d.input) (z.tokens d.output) p q
    (addr d.input) (addr d.output) (Setup.output d z.pool v) m

def Evidence (k : Scopes) (z : System) (d : Route) (p q : Process) (v : Nat) (m : EVM.Bytes)
    (u w : DSL.State) :=
  ∃ ea eb mid,
    (Batch.debit p (addr d.input) m).Payment (k d.input) (z.tokens d.input) u p
      p.journal mid q.journal ea ∧
    (Batch.credit p (addr d.output) (Setup.output d z.pool v) m).Payment
      (k d.output) (z.tokens d.output) w p mid q.journal q.journal eb

def Seen (k : Scopes) (z : System) (d : Route) (p q : Process) (v : Nat) (m : EVM.Bytes)
    (obs : List Observation) :=
  Batch.SwapSeen (k d.input) (k d.output) (z.tokens d.input) (z.tokens d.output) p q
    (addr d.input) (addr d.output) (Setup.output d z.pool v) m obs

variable {k : Scopes} {z : System} {d : Route} {p q : Process} {r v dl : Nat} {tail : List Nat}
  {u w : DSL.State} {m : EVM.Bytes}

theorem different {a b : Nat} (ha : listed a) (hb : listed b) (ne : a ≠ b) :
    addr a ≠ addr b := fun eq => ne ((listed_val ha).symm.trans
      ((congrArg Fin.val eq).trans (listed_val hb)))

theorem advanced (h : Linked k p.journal z) (loc : AtPool p.env) (other : p.env.sender.val ≠ 257)
    (price : Priced d z.pool (dx p.env) (minimum p.env) r v) (paid : Paid k z d p q v m) :
    ∃ u w, Evidence k z d p q v m u w ∧ Transfers z d p.env v u w ∧
      Custody (after d z.pool (dx p.env) v) (swapped z.tokens d u w) ∧
      Settled k q z.pool (swapped z.tokens d u w) := by
  unfold Paid at paid
  have kept := paid.kept
  obtain ⟨u,w,ea,eb,mid,ca,cb⟩ := paid.payments
  have callA : Child (z.tokens d.input) "transferFrom" [p.env.sender.val,257,dx p.env] u := by
    rw [← loc.fixed]
    exact ca.child
  have callB : Child (z.tokens d.output) "transfer" [p.env.sender.val,Setup.output d z.pool v] w :=
    cb.child
  have owner : q.env.owner = p.env.owner := by rw [kept.env]
  have target : q.env.codeAt = p.env.codeAt := by rw [kept.env]
  refine ⟨u,w,⟨ea,eb,mid,ca,cb⟩,⟨callA,callB⟩,
    h.valid.exchange p.env.sender.isLt other price callA callB,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨owner.trans loc.owner,target.trans loc.target⟩
  · rw [image,target,kept.code]; exact h.image loc
  · rw [kept.code]; exact h.token
  · rw [owner]
    exact (h.rep loc).stable kept.pool.1
  · intro a ha
    by_cases src : a = d.input
    · subst a; rw [swapped,ite_eq_left rfl]; exact ca.rep
    by_cases dst : a = d.output
    · subst a; rw [swapped,ite_eq_right d.separate.symm,ite_eq_left rfl]; exact cb.rep
    rw [swapped,ite_eq_right src,ite_eq_right dst]
    have diff := kept.others (addr a) (by
      simp [different ha (inputListed d) src,different ha (outputListed d) dst])
    exact fun c hc => (congrFun diff.1 c.slot).trans (h.funds a ha c hc)
  · rw [owner]; exact kept.lock
  · rw [kept.env]; exact paid.mutable

theorem payments (h : Linked k p.journal z) (loc : AtPool p.env)
    (scope : Tracked k p.env.sender.val) (rw : p.env.readOnly = false)
    (price : Priced d z.pool (dx p.env) (minimum p.env) r v)
    (cpu : p.cpu = ⟨1133,[0,1],m⟩)
    (scratch : Batch.Scratch (addr d.input) (addr d.output) (Setup.output d z.pool v) m) :
    (V1.Abort p ∧ ¬ Funded z d p v) ∨
    ∃ q, Path p q ∧ Paid k z d p q v m ∧ Seen k z d p q v m q.observations ∧
      (Funded z d p v → 47090 ≤ q.env.gas) := by
  have ca := h.enabled (c := (Batch.debit p (addr d.input) m).site) scope loc.owner
    (inputListed d) rfl rfl rfl price.wire
  have cb := h.enabled (c := (Batch.credit p (addr d.output) (Setup.output d z.pool v) m).site)
    scope loc.owner (outputListed d) rfl rfl rfl price.fit
  have step := Batch.swapDetailed (h.image loc) cpu loc.fixed scratch
    (different (inputListed d) (outputListed d) d.separate)
    (by rw [loc.owner]; exact Ne.symm (listed_other (inputListed d)))
    (by rw [loc.owner]; exact Ne.symm (listed_other (outputListed d)))
    ca cb (Funded z d p v) (by
      rintro ⟨depth,gas,u,w,a,b⟩
      rw [← loc.fixed] at a
      exact ⟨by omega,depth,rw,⟨u,a⟩,⟨w,b⟩⟩)
  rcases step with fail | ⟨q,path,paid,witness,limit⟩
  · exact .inl fail
  · refine .inr ⟨q,path,paid,witness.seen,?_⟩
    intro ok
    have := limit ok
    have := ok.2.1
    omega

end FormalEVM.Stable.Trade
