import FormalEVM.ThreePool.TradeHints
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.Remote.Sequence.Pair

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
open IR.Auto.FrameProof.Remote.Sequence
set_option maxHeartbeats 6000000
set_option maxRecDepth 64000

def tradeWords (a : Pool) :=
  ampWords a ∧ remoteWords a ∧ a.fee < modulus ∧ a.adminFee < modulus

def tradeSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods tradeRows).length = 1 ∧ ∀ d ∈ pick methods tradeRows,
    Remote.Sequence.Linked c p (Eventful.Ready tradeWords storage) storage d

theorem tradePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods tradeRows) (pick tags tradeRows) [tradeBody] = true := by
  rw [destinations]
  verify_sequence_paths

def tradeCase (u v : Nat) := obligations
  (fun d t => pair (Eventful.Ready tradeWords storage) storage d t 4 36 u v)
  (pick methods tradeRows) [tradeBody]

theorem tradeMeaning
    (bad : ∀ u v, u < 2^256 → v < 2^256 → ¬ distinct 3 u v → tradeCase u v)
    (ok : ∀ u v, distinct 3 u v → tradeCase u v) :
    obligations (Remote.Sequence.Semantics (Eventful.Ready tradeWords storage) storage)
      (pick methods tradeRows) [tradeBody] := by
  apply addWrite
  · exact ⟨rfl,ofPair (x := 4) (y := 36) (limit := 3)
      (fun i j h k hij => And.left (bad i j h k hij)) (fun i j h => And.left (ok i j h))⟩
  exact True.intro

theorem tradeOfMachine
    (bad : ∀ u v, u < 2^256 → v < 2^256 → ¬ distinct 3 u v → tradeCase u v)
    (ok : ∀ u v, distinct 3 u v → tradeCase u v) : tradeSet code plan :=
  Remote.Sequence.certify (ts := [tradeBody]) (indices := tradeRows) entries rfl allTags
    (by decide +kernel) tradePaths (tradeMeaning bad ok)

end FormalEVM.ThreePool
