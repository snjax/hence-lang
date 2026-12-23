import Hence.IR.Auto.Relation.Lifecycle.Factory
/-! Lift a scalar property of the source to an arbitrary finite series of calls on
    the indexed implementation, starting at any sound storage image. -/

namespace Hence.IR.Auto.Relation
open World World.Execution Proof.Account

def WorldProperty (d : DSL.Contract) (l : Layout) (name : String) (cap : Nat)
    (code : EVM.Bytes) (measure : DSL.Expr) (order : DSL.Property.Order) : Prop :=
  ∀ (a : Address) (j : State), Calls.precompile a = false → j.ledger.code a = code →
    (∀ k, k < EVM.modulus → j.ledger.state.original a k < EVM.modulus) →
    Sound d l name cap (project j a) →
    ∀ calls : List Invocation, (∀ i ∈ calls, i.frame.owner = a ∧ i.frame.codeAt = a) →
      ∃ receipts final, series calls j = some (receipts,final) ∧
        DSL.Property.Ordered measure (decode l name (project j a))
          (decode l name (project final a)) order

theorem worldHistories {d l name cap code F measure order}
    (rt : Routed d l code (PostWith F d l name cap code)) (plan : StorageMap d l)
    (ext : Extension.Transparent d code)
    (total : ∀ s, DSL.Property.Ordered measure s s order)
    (steps : DSL.Property.Monotone d measure order) :
    WorldProperty d l name cap code measure order := by
  intro a j ordinary img orig valid calls same
  obtain ⟨receipts,final,last,exec,_,_,_,_,_,eq,hist⟩ :=
    Lifecycle.histories rt plan ext (j := j) (a := a)
      (first := decode l name (project j a)) ⟨ordinary,img,orig,valid,rfl,.nil⟩ calls same
  refine ⟨_,_,exec,?_⟩
  rw [eq]
  exact hist.ordered total steps

end Hence.IR.Auto.Relation
