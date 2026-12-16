import FormalEVM.ThreePool.SingleWriteHints
import FormalEVM.ThreePool.KernelBindings
import FormalEVM.ThreePool.RemoteBindings
import FormalEVM.ThreePool.Entry
import FormalEVM.IR.Auto.Remote.Sequence.Domain

namespace FormalEVM.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000

def singleWriteWords (a : Pool) :=
  ampWords a ∧ remoteWords a ∧ a.token < 2^160 ∧ a.fee < modulus ∧ a.adminFee < modulus

def singleWriteSet (c : Bytes) (p : Bucket.Plan) : Prop :=
  (pick methods singleWriteRows).length = 1 ∧ ∀ d ∈ pick methods singleWriteRows,
    Remote.Sequence.Linked c p (Eventful.Ready singleWriteWords storage) storage d

theorem singleWritePaths : verifyWith Remote.Sequence.check code plan (jumpdests code)
    (pick methods singleWriteRows) (pick tags singleWriteRows) [singleWriteBody] = true := by
  rw [destinations]
  verify_sequence_paths

def singleWriteCase (n : Nat) := obligations
  (fun d t => Remote.Sequence.guarded (Eventful.Ready singleWriteWords storage) storage d t 36 n)
  (pick methods singleWriteRows) [singleWriteBody]

theorem singleWriteRejected : ∀ n, ¬ n < 3 → n < 2^256 → singleWriteCase n := by
  intro n bad hn
  apply addWrite
  · intro j f a s history ready data bound
    obtain ⟨fits,bounds⟩ := ready
    have hx := Remote.deniedIndex bad hn
    simp only [singleWriteBody, ↓Remote.Sequence.atFlag, ↓Remote.Sequence.atIndex, Remote.replaceWord, ↓reduceIte, bad]
    split <;> cases killed : a.killed <;>
      sequence_simp [Remote.admitted,Remote.fromWords,List.range_succ,Remote.replaceWord,bad,hn,hx,killed,bound]
  exact True.intro

theorem singleWriteMeaning (ok : ∀ n, n < 3 → singleWriteCase n) : obligations
    (Remote.Sequence.Semantics (Eventful.Ready singleWriteWords storage) storage)
    (pick methods singleWriteRows) [singleWriteBody] := by
  apply addWrite
  · exact ⟨rfl,Remote.Sequence.ofGuarded (atByte := 36) (limit := 3)
      (fun n h hn => And.left (singleWriteRejected n h hn)) (fun n h => And.left (ok n h))⟩
  exact True.intro

theorem singleWriteOfMachine (ok : ∀ n, n < 3 → singleWriteCase n) : singleWriteSet code plan := by
  apply Remote.Sequence.certify (ts := [singleWriteBody]) (indices := singleWriteRows) entries rfl allTags
    (by decide +kernel) singleWritePaths
  exact singleWriteMeaning ok

end FormalEVM.ThreePool
