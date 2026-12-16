import FormalEVM.IR.Auto.ServicePreflight
import FormalEVM.World.LeafHistory

/-! Recover all receipts once for finite service histories. Reuse the normal
    admission and activation checks and compose additional leaf certificates
    over the very same journals. Fuel exhaustion rejects the certificate. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run drive project
set_option maxHeartbeats 550000

def collect (owner : Address) (fuel : Nat) (admit : FrameTest) (j : State) :
    List Request → Option (List RecordedCall × State)
  | [] => some ([],j)
  | i :: rest =>
    let f := i.frame
    let k := i.credit j
    if i.payable j ∧ f.owner = owner ∧ f.codeAt = owner ∧ Calls.precompile f.codeAt = false ∧
        admit k f = true then
      match drive k fuel (start k f) with
      | none => none
      | some o =>
        match collect owner fuel admit (i.settle j o) rest with
        | none => none
        | some (qs,last) => some (i.record j o :: qs,last)
    else none

variable {owner : Address} {fuel : Nat} {admit : FrameTest} {j k : State}
  {inputs : List Request} {qs : List RecordedCall}

theorem collect.sound (cheap : FrameTest)
    (pass : collect owner fuel admit j inputs = some (qs,k)) :
    driveJournal j inputs = some (qs,k) ∧ preflight owner fuel admit cheap j inputs = true ∧
    ∀ q ∈ qs, q.frame.owner = owner := by
  induction inputs generalizing j qs with
  | nil =>
    simp only [collect,Option.some.injEq,Prod.mk.injEq] at pass
    obtain ⟨rfl,rfl⟩ := pass
    exact ⟨rfl,rfl,by simp⟩
  | cons i rest ih =>
    rw [collect] at pass
    split at pass
    next ok =>
      split at pass
      · contradiction
      next o done =>
        split at pass
        · contradiction
        next tail last found =>
          cases pass
          obtain ⟨performed,test,all⟩ := ih found
          have ran := Coverage.Probe.completed ok.2.2.2.1 done
          refine ⟨?_,?_,?_⟩
          · simp only [driveJournal,ok.1,not_true_eq_false,ite_false,ran,bind,Option.bind,performed,
              pure,Pure.pure]
          · rw [preflight]
            rw [ite_eq_left ok]
            simp only [done]
            split
            · exact Bool.or_eq_true_iff.mpr (.inr (Coverage.Probe.of_drive ok.2.2.2.1 done))
            · exact test
          · intro q mem
            rcases List.mem_cons.mp mem with rfl|mem
            · exact ok.2.1
            · exact all q mem
    · contradiction

def Linked (l : LeafSpec) (qs : List RecordedCall) (k : State) : Prop :=
  (∀ q ∈ qs, Watched l.inspect q.entry (start q.entry q.frame) q.receipt) ∧ l.ready k

theorem link (l : LeafSpec) (initial : l.ready j)
    (played : driveJournal j inputs = some (qs,k))
    (away : ∀ q ∈ qs, q.frame.owner ≠ l.target)
    (covers : ∀ q ∈ qs, l.acceptsAll q.receipt.observed) : Linked l qs k := by
  induction inputs generalizing j qs with
  | nil =>
    simp only [driveJournal,Option.some.injEq,Prod.mk.injEq] at played
    obtain ⟨rfl,rfl⟩ := played
    exact ⟨by simp,initial⟩
  | cons i rest ih =>
    simp only [driveJournal,bind,Option.bind,pure,Pure.pure] at played
    split at played
    · contradiction
    split at played
    · contradiction
    next o ran =>
      dsimp only at played
      split at played
      · contradiction
      next result tail =>
        obtain ⟨tailQs,last⟩ := result
        cases played
        have entry : l.ready (i.credit j) :=
          l.transport initial (congrFun (i.images j) _) (congrFun (i.slots j) _)
        have opened : l.ready (i.enter j) :=
          l.transport initial (congrFun (i.opened j).1 _) (congrFun (i.opened j).2 _)
        have tree := (watchRun (protect := Executed) (fun _ h => h) rfl ran).2.1
        obtain ⟨watch,pending⟩ := l.watch tree entry entry (away _ (.head _)) (covers _ (.head _))
        have settled : l.ready (i.settle j o) := by
          unfold Request.settle Attempt.finish
          split
          · split <;> assumption
          · exact opened
        obtain ⟨next,finish⟩ := ih settled tail (fun q h => away q (.tail _ h))
          (fun q h => covers q (.tail _ h))
        refine ⟨?_,finish⟩
        intro q mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact watch
        · exact next q mem

end FormalEVM.IR.Auto.ServiceReplay
