import FormalEVM.ThreePool.Single
import FormalEVM.IR.Auto.Remote.Domain

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

def singleCase (n : Nat) := obligations
  (fun d t => Remote.guarded (Eventful.Ready singleWords storage) storage d t 36 n)
  (pick methods singleRows) [singleBody]

theorem singleRejected : ∀ n, ¬ n < 3 → n < 2^256 → singleCase n := by
  intro n bad hn
  apply addWrite
  · revert n
    reject_index [singleBody]
  exact True.intro

theorem singleMeaningOfMachine (ok : ∀ n, n < 3 → singleCase n) :
    obligations (Remote.Semantics (Eventful.Ready singleWords storage) storage)
      (pick methods singleRows) [(true,singleBody)] := by
  apply addWrite
  · exact ⟨rfl,Remote.ofGuarded (atByte := 36) (limit := 3)
      (fun n h hn => And.left (singleRejected n h hn)) (fun n h => And.left (ok n h))⟩
  exact True.intro

theorem singleOfMachine (ok : ∀ n, n < 3 → singleCase n) : singleSet code plan :=
  Remote.certify (ts := [(true,singleBody)]) (indices := singleRows) entries rfl allTags
    (by decide +kernel) singlePaths (singleMeaningOfMachine ok)

end FormalEVM.ThreePool
