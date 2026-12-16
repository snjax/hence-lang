import FormalEVM.IR.Auto.ServiceTotalHistory
import FormalEVM.World.CodeNetwork

/-! Service invocations sharing the entire reversible world. The input to
    each call is a message and an optional transaction opening. Account
    balances, code and storage come from the preceding committed journal.
    This models frame entry, not transaction signature, nonce or fee processing. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

structure Request extends Invocation where
  keep : Bool := true

namespace Request

/-- Value transfer precedes execution, but a failed frame or an outer
    discard restores the journal from before the transfer. -/
def payable (i : Request) (j : State) : Prop :=
  i.frame.value ≤ j.ledger.balance i.frame.sender ∧ (i.frame.readOnly = true → i.frame.value = 0)

instance (i : Request) (j : State) : Decidable (i.payable j) := by
  unfold payable
  infer_instance

def credit (i : Request) (j : State) : State :=
  let s := i.enter j
  {s with ledger := s.ledger.transfer i.frame.sender i.frame.owner i.frame.value}

def settle (i : Request) (j : State) (o : Outcome) : State :=
  if i.keep then o.finish (i.enter j) else i.enter j

def record (i : Request) (j : State) (o : Outcome) : RecordedCall :=
  ⟨i.credit j, i.frame, o, i.keep⟩

theorem opened (i : Request) (j : State) : (i.enter j).ledger.code = j.ledger.code ∧
    (i.enter j).ledger.state.current = j.ledger.state.current := by
  unfold Invocation.enter
  split <;> exact ⟨rfl,rfl⟩

theorem slots (i : Request) (j : State) : (i.credit j).ledger.state.current = j.ledger.state.current := by
  unfold credit Calls.Ledger.transfer
  dsimp only
  split <;> exact (i.opened j).2

theorem images (i : Request) (j : State) : (i.credit j).ledger.code = j.ledger.code := by
  unfold credit Calls.Ledger.transfer
  dsimp only
  split <;> exact (i.opened j).1

theorem installed {i : Request} {j : State} {o : Outcome}
    (ran : run (i.credit j) i.frame = some o) : (i.settle j o).ledger.code = j.ledger.code := by
  have next := (watchRun (protect := fun _ _ _ => True) (by intros; trivial) (i.images j) ran).2.2
  unfold settle Attempt.finish
  split
  · split
    · exact next
    · exact (i.opened j).1
  · exact (i.opened j).1

theorem stored (i : Request) (j : State) (o : Outcome) :
    (i.record j o).after.current = (i.settle j o).ledger.state.current i.frame.owner := by
  cases keep : i.keep <;> cases ok : o.exit.success <;>
    simp [RecordedCall.after, record, project, settle, Attempt.finish, keep, ok, i.slots, (i.opened j).2]

end Request

def driveJournal (j : State) : List Request → Option (List RecordedCall × State)
  | [] => some ([],j)
  | i :: rest => do
    if ¬ i.payable j then none else
      let o ← run (i.credit j) i.frame
      let (qs,k) ← driveJournal (i.settle j o) rest
      return (i.record j o :: qs,k)

/-- Preflight, source input conditions and coverage apply to the actual
    credited journal. No receipt is supplied as part of a request. -/
def ReadyJournal (owner : Address) (allowed : Domain)
    (j : State) : List Request → Prop
  | [] => True
  | i :: rest =>
    i.payable j ∧ i.frame.owner = owner ∧ i.frame.codeAt = owner ∧
      allowed (i.credit j) i.frame ∧ Coverage.Children (i.credit j) i.frame ∧
      ∀ o, run (i.credit j) i.frame = some o → ReadyJournal owner allowed (i.settle j o) rest

theorem driveJournal_total {body owner allowed} {st : EVM.Storage.State} {j : State} {inputs : List Request}
    (cert : Coverage.accepts body = true) (start : j.ledger.state.current owner = st.current)
    (img : j.ledger.code owner = body) (native : Calls.precompile owner = false)
    (fit : ReadyJournal owner allowed j inputs) :
    ∃ qs k last, driveJournal j inputs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = inputs.map (fun i => (i.frame,i.keep)) ∧
      Recorded body owner allowed st qs last ∧ k.ledger.state.current owner = last.current := by
  induction inputs generalizing st j with
  | nil => exact ⟨[],j,st,rfl,rfl,.nil,start⟩
  | cons i rest ih =>
    obtain ⟨funds,own,addr,domain,children,tail⟩ := fit
    have image : Installed body (i.credit j) i.frame :=
      ⟨addr.trans own.symm, by rw [i.images,addr,img], by rw [addr,native]⟩
    obtain ⟨o,ran⟩ := Coverage.run_total cert image.image image.native children
    have carry : (i.settle j o).ledger.state.current owner = (i.record j o).after.current :=
      own ▸ (i.stored j o).symm
    obtain ⟨qs,k,last,played,ordered,record,final⟩ := ih carry (by rw [Request.installed ran,img]) (tail o ran)
    refine ⟨i.record j o :: qs,k,last,?_,?_,.cons own image domain ?_ ran record,final⟩
    · simp only [driveJournal, funds, not_true_eq_false, ite_false, ran, bind, Option.bind, played, pure, Pure.pure]
    · exact congrArg (List.cons (i.frame,i.keep)) ordered
    · simp only [RecordedCall.before, Request.record, project, i.slots, own, start]

end FormalEVM.IR.Auto.ServiceReplay
