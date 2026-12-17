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

variable {α : Type}

/-- A single chain of model states, shared across siblings and transactions.
    Both unsuccessful execution and an outer discard restore the entry model. -/
inductive Sequence (l : LeafSpec α) : α → List RecordedCall → α → Prop
  | nil {s} : Sequence l s [] s
  | cons {q : RecordedCall} {qs s u v} (entry : l.ready q.entry s)
      (here : q.frame.owner = l.target → q.frame.codeAt = l.target ∧
        l.post q.entry q.frame q.receipt s u ∧ q.receipt.observed = [])
      (nested : q.frame.owner ≠ l.target → l.Flow q.entry (start q.entry q.frame) q.receipt s s u)
      (pending : l.ready q.receipt.pending u)
      (tail : Sequence l (if q.keep && q.receipt.exit.success then u else s) qs v) :
      Sequence l s (q :: qs) v

def Linked (l : LeafSpec α) (s : α) (qs : List RecordedCall) (k : State) : Prop :=
  (∀ q ∈ qs, Watched l.inspect q.entry (start q.entry q.frame) q.receipt) ∧
    ∃ v, Sequence l s qs v ∧ l.ready k v

/-- Sender fee settlement preserves the peer state carried by LeafSpec.
    A failed or discarded caller keeps the opening peer model. -/
theorem Request.leafReady (i : Request) (j : State) (o : Outcome)
    {l : LeafSpec α} {s u : α} (opened : l.ready (i.enter j) s) (pending : l.ready o.pending u) :
    l.ready (i.settle j o) (if i.keep && o.exit.success then u else s) := by
  refine l.transport ?_ (congrFun (i.settled j o).1 _) (congrFun (i.settled j o).2 _)
  cases i.keep <;> cases exit : o.exit.success <;>
    simp only [Attempt.finish,exit,Bool.and_true,Bool.and_false,
      Bool.false_eq_true,ite_false,ite_true] <;> assumption

theorem link (l : LeafSpec α) {s : α} (initial : l.ready j s)
    (played : driveJournal j inputs = some (qs,k))
    (root : ∀ q ∈ qs, q.frame.owner = l.target → q.frame.codeAt = l.target ∧ l.accepts q.frame)
    (covers : ∀ q ∈ qs, l.acceptsAll q.receipt.observed) : Linked l s qs k := by
  induction inputs generalizing j qs s with
  | nil =>
    simp only [driveJournal,Option.some.injEq,Prod.mk.injEq] at played
    obtain ⟨rfl,rfl⟩ := played
    exact ⟨by simp,s,.nil,initial⟩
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
        have entry : l.ready (i.credit j) s :=
          l.transport initial (congrFun (i.images j) _) (congrFun (i.slots j) _)
        have opened : l.ready (i.enter j) s :=
          l.transport initial (congrFun (i.opened j).1 _) (congrFun (i.opened j).2 _)
        obtain ⟨exec,tree,_⟩ := watchRun (protect := Executed) (fun _ h => h) rfl ran
        have step : ∃ u, Watched l.inspect (i.credit j) (start (i.credit j) i.frame) o ∧
            (i.frame.owner = l.target → i.frame.codeAt = l.target ∧
              l.post (i.credit j) i.frame o s u ∧ o.observed = []) ∧
            (i.frame.owner ≠ l.target → l.Flow (i.credit j) (start (i.credit j) i.frame) o s s u) ∧
            l.ready o.pending u := by
          by_cases same : i.frame.owner = l.target
          · obtain ⟨atCode,valid⟩ := root _ (.head _) same
            obtain ⟨empty,u,post,next⟩ := l.certify entry same atCode valid exec
            exact ⟨u,Gate.noCalls tree empty,fun _ => ⟨atCode,post,empty⟩,fun ne => (ne same).elim,next⟩
          obtain ⟨watch,u,flow,next⟩ := l.watch tree entry entry same (covers _ (.head _))
          exact ⟨u,watch,fun eq => (same eq).elim,fun _ => flow,next⟩
        obtain ⟨u,watch,here,flow,pending⟩ := step
        have settled := i.leafReady j o (l := l) opened pending
        obtain ⟨next,v,tailFlow,finish⟩ := ih settled tail (fun q h => root q (.tail _ h))
          (fun q h => covers q (.tail _ h))
        refine ⟨?_,v,.cons entry here flow pending tailFlow,finish⟩
        intro q mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact watch
        · exact next q mem

end FormalEVM.IR.Auto.ServiceReplay
