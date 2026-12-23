import Hence.IR.Auto.Relation.Lifecycle
import Hence.IR.Auto.Relation.Mixed

namespace Hence.IR.Auto.Relation.Lifecycle
open World World.Execution Proof.Account
def Factory (d : DSL.Contract) (entry : DSL.Method) (l : Layout) (name : String)
    (cap : Nat) (init c : EVM.Bytes) :=
  ∀ creator target ledger access (args : List Nat),
    Calls.precompile target = false → vacant ledger target → entry.toSignature.accepts args = true →
    let input := init ++ args.flatMap (EVM.write 32)
    let valid := DSL.Source.Factory.initializes ⟨⟨d,[]⟩,entry⟩ creator.val args []
    Starts (JointWrites l name cap) d l name cap input c creator target ledger access
      (valid {result := .success 0}) ∨
      (valid {result := .failure .empty} DSL.empty ∧ ∃ paid, ∀ gas ≥ paid,
        EVM.Deployment.run input creator.val target.val 0 gas access = .reverted [] paid)

theorem factory {raw d entry l name cap bs init c} (v : Installed raw d entry l name cap bs init c)
    (plan : StorageMap d l) (ext : Extension.Transparent d c) :
    Factory d entry l name cap init c := by
  intro creator target ledger access args ordinary free valid
  cases guard : Batch.Pairwise.clean bs.distinct creator.val args with
  | false =>
    obtain ⟨failed,revert⟩ := v.proof.denied creator.val target.val args access creator.isLt valid guard
    exact .inr ⟨failed,_,revert⟩
  | true =>
    have ok := v.proof.progress creator.val target.val args access creator.isLt valid guard
    have first := v.initializes creator.val target.val access args creator.isLt valid guard
    exact .inl (starts v.proof.runtime plan ext ordinary free ok first)
end Hence.IR.Auto.Relation.Lifecycle
