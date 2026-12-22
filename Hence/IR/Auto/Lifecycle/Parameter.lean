import Hence.IR.Auto.Lifecycle.Factory
import Hence.IR.Auto.Parameter

namespace Hence.IR.Auto.Lifecycle
open World World.Execution Proof.Account
variable {d : DSL.Contract} {l : Layout} {init c : Bytes} {entry : DSL.Method}

theorem single {raw key bits} (v : Parameterized raw d entry l key bits init c)
    (plan : StorageMap d l) (ext : Extension.Transparent d c) : Factory d entry l init c := by
  intro creator target ledger access args ordinary free valid
  obtain ⟨x,rfl,bound⟩ : ∃ x, args = [x] ∧ x < 2^bits := by
    rcases v.signature with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
      (match args with
       | [] => simp [DSL.Signature.accepts,h] at valid
       | [x] => exact ⟨x,rfl,by simpa [DSL.Signature.accepts,h,DSL.Ty.fits] using valid⟩
       | _::_::_ => simp [DSL.Signature.accepts,h] at valid)
  have ok := v.progress creator.val target.val x access bound
  have first := v.initializes creator.val target.val access x creator.isLt bound
  dsimp only
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact .inl (starts v.runtime plan ext ordinary free ok first)

end Hence.IR.Auto.Lifecycle
