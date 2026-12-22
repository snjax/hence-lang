import Hence.IR.Auto.Lifecycle.Factory
import Hence.IR.Auto.Batch

namespace Hence.IR.Auto.Lifecycle
open World World.Execution Proof.Account
variable {d : DSL.Contract} {l : Layout} {init c : Bytes} {entry : DSL.Method}

theorem batch {raw bs} (v : Constructed raw d entry l bs init c)
    (plan : StorageMap d l) (ext : Extension.Transparent d c) : Factory d entry l init c := by
  intro creator target ledger access args ordinary free valid
  cases guard : Batch.Pairwise.clean bs.distinct creator.val args with
  | false =>
    obtain ⟨failed,revert⟩ := v.denied creator.val target.val args access creator.isLt valid guard
    exact .inr ⟨failed,_,revert⟩
  | true =>
    have ok := v.progress creator.val target.val args access creator.isLt valid guard
    have first := v.initializes creator.val target.val access args creator.isLt valid guard
    exact .inl (starts v.runtime plan ext ordinary free ok first)

end Hence.IR.Auto.Lifecycle
