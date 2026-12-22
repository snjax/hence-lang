import Hence.IR.Auto.Lifecycle
import Hence.DSL.Source.Factory

namespace Hence.IR.Auto.Lifecycle
open World World.Execution Proof.Account
variable {d : DSL.Contract} {l : Layout} {init c : Bytes} {entry : DSL.Method}

theorem starts {creator target : Address} {ledger : Calls.Ledger Accounts}
    {access : EVM.Deployment.AccessList} {s : EVM.Storage.State} {paid : Nat}
    {initial : DSL.State → Prop}
    (rt : Runtime d l c) (plan : StorageMap d l) (ext : Extension.Transparent d c)
    (ordinary : Calls.precompile target = false) (free : vacant ledger target)
    (ok : ∀ gas ≥ paid, EVM.Deployment.run init creator.val target.val 0 gas access = .created c s paid)
    (first : initial (state l s) ∧ Good d l s) :
    Starts d l init c creator target ledger access initial := by
  refine ⟨paid,fun gas enough => ⟨_,_,ok gas enough,?_,first.1,published rt plan ext ledger ordinary first.2⟩⟩
  rw [launch,ite_eq_left free,ok gas enough]

/-- A canonical input can be rejected at a sufficient budget only when the
    model itself admits that exact constructor failure on the empty state. -/
def Factory (d : DSL.Contract) (entry : DSL.Method) (l : Layout) (init c : Bytes) :=
  ∀ creator target ledger access (args : List Nat),
    Calls.precompile target = false → vacant ledger target → entry.toSignature.accepts args = true →
    let input := init ++ args.flatMap (EVM.write 32)
    let valid := DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ creator.val args []
    Starts d l input c creator target ledger access (valid {result := .success 0}) ∨
      (valid {result := .failure .empty} DSL.empty ∧ ∃ paid, ∀ gas ≥ paid,
        EVM.Deployment.run input creator.val target.val 0 gas access = .reverted [] paid)

end Hence.IR.Auto.Lifecycle
