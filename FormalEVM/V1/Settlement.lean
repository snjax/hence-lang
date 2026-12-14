import FormalEVM.V1.Setup

namespace FormalEVM.V1.Order
open World World.Execution World.Calls
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

/-- Both successful calls are certified executions on the same shared journal.
    A token's post-state remains visible to the parent and to the next call. -/
structure Paid (ka kb : Token.Scope) (sa sb : DSL.State) (o : Order) (p : Process)
    (a b : Outcome) : Prop where
  good : o.valid
  mutable : p.env.readOnly = false
  resultA : (o.first p).Result ka sa (o.startA p) a
  yesA : a.exit.success = true
  resultB : (o.second p).Result kb sb (o.startB p a) b
  yesB : b.exit.success = true

variable {o : Order} {p : Process} {a b : Outcome}
variable {ka kb : Token.Scope} {sa sb : DSL.State}

/-- Disjoint accounts let us obtain the second token's representation from
    the entry model, without assuming an intermediate assertion. -/
private theorem secondEnabled (good : o.valid)
    (h : (o.first p).Result ka sa (o.startA p) a) (yes : a.exit.success = true)
    (cert : (o.second p).Enabled kb sb p) :
    (o.second p).Enabled kb sb (o.startB p a) := by
  obtain ⟨codeEq,_,origEq,_,isolated⟩ := h.noninterference yes
  have unchanged := (isolated _ (o.distinct p good)).1
  refine ⟨cert.native,?_,cert.valid,?_,cert.fits,?_⟩
  · rw [show (o.startB p a).journal.ledger.code = p.journal.ledger.code from codeEq]
    exact cert.installed
  · intro k member
    exact (congrFun unchanged k.slot).trans (cert.rep k member)
  · have env :
        context (o.startB p a).journal ((o.second p).child (o.startB p a)) =
          context p.journal ((o.second p).child p) := by
      have orig : (o.startB p a).journal.ledger.state.original =
          p.journal.ledger.state.original := origEq
      rw [context,orig]; rfl
    rw [env]
    exact cert.covers

/-- From TSTORE up to the reserve-update block. All gas budgets and call depths
    are allowed. A failed second call restores the pre-pool checkpoint, even
    if the first CALL had already committed balance, allowance and log updates. -/
theorem settlement (good : o.valid) (installed : image p = code) (cpu : p.cpu = o.ready)
    (certA : (o.first p).Enabled ka sa p) (certB : (o.second p).Enabled kb sb p) :
    Abort p ∨ ∃ a b, o.Paid ka kb sa sb p a b ∧ Path p (o.finish p a b) := by
  cases ro : p.env.readOnly with
  | true => exact .inl (denied installed cpu ro)
  | false =>
    rcases aborted (setup good installed cpu ro) with fail|path
    · exact .inl fail
    have first : (o.first p).Enabled ka sa (o.startA p) :=
      ⟨certA.native,certA.installed,certA.valid,certA.rep,certA.fits,certA.covers⟩
    rcases Site.checkedCall (p := o.startA p) (o.siteA p) (o.smallA p) installed first with fail|⟨a,ha,yesA,execA⟩
    · exact .inl (fail.prev path)
    have pathA := path.trans execA
    have codeA : image ((o.first p).after (o.startA p) a) = code :=
      (congrFun (ha.noninterference yesA).1 p.env.codeAt).trans installed
    rcases aborted (again good codeA) with fail|prepB
    · exact .inl (fail.prev pathA)
    have pathB := pathA.trans prepB
    have second := secondEnabled good ha yesA certB
    rcases Site.checkedCall (p := o.startB p a) (o.siteB p) (o.smallB p) codeA second with fail|⟨b,hb,yesB,execB⟩
    · exact .inl (fail.prev pathB)
    exact .inr ⟨a,b,⟨good,ro,ha,yesA,hb,yesB⟩,pathB.trans execB⟩

end FormalEVM.V1.Order
