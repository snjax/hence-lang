import Hence.IR.Auto.Lifecycle
import Hence.IR.Auto.CreationGas

namespace Hence.IR.Auto.Lifecycle
open World World.Execution Proof.Account
variable {d : DSL.Contract} {l : Layout} {init c : Bytes}

def Plain (d : DSL.Contract) (l : Layout) (init c : Bytes) :=
  ∀ creator target ledger access, Calls.precompile target = false → vacant ledger target →
    Starts d l init c creator target ledger access
      (fun x => d.initializes creator.val [] {result := .success 0} x)

theorem plain {raw xs} (v : Verified raw d l xs init c)
    (plan : StorageMap d l) (ext : Extension.Transparent d c) : Plain d l init c := by
  intro creator target ledger access ordinary free
  refine ⟨Genesis.cap xs (slot l) init c + EVM.Deployment.accessFee access,?_⟩
  intro gas enough
  obtain ⟨s,paid,_,ran⟩ := v.creationGas rfl creator.val target.val gas access enough
  obtain ⟨_,_,first,good,rt⟩ := v.installed creator.isLt ran
  exact ⟨s,paid,ran,by rw [launch,ite_eq_left free,ran],first,published rt plan ext ledger ordinary good⟩

end Hence.IR.Auto.Lifecycle
