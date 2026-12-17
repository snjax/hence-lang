import FormalEVM.IR.Auto.ServiceTotalHistory
import FormalEVM.World.CodeNetwork

/-! Service invocations sharing the entire reversible world. The input to
    each call is a message and an optional transaction opening. Account
    balances, code and storage come from the preceding committed journal.
    An optional effective gas price selects ordinary Cancun call fees.
    Signing, nonce sequencing and fee recipients are external. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

structure Request extends Invocation where
  keep : Bool := true

  /-- None retains frame-only execution. Some 0 still marks a live sender. -/
  fee : Option Nat := none
  access : EVM.Deployment.AccessList := []

namespace Request

def intrinsic (data : Bytes) : Nat :=
  data.foldl (fun n b => n + if b == 0 then 4 else 16) 21000

def limit (i : Request) : Nat :=
  i.frame.gas + intrinsic i.frame.data + EVM.Deployment.accessFee i.access

/-- Derive the opening and frame from the same transaction. Duplicates are
    charged for every occurrence, while warming the union of all keys. -/
def funded (sender target : Address) (value : Nat) (data : Bytes) (gas price : Nat)
    (now : Fin EVM.modulus) (access : EVM.Deployment.AccessList := [])
    (coinbase : Option Address := none) : Option Request := do
  let base := intrinsic data + EVM.Deployment.accessFee access
  guard (base ≤ gas ∧ gas < 2^64 ∧ price < EVM.modulus)
  guard (!Calls.precompile target && !Calls.precompile sender)
  guard (access.all fun (a,ks) => decide (a < 2^160) && ks.all (· < EVM.modulus))
  let entry : Opening := {
    timestamp := now
    warm := fun a => a == sender || a == target || Calls.precompile a ||
      coinbase == some a || access.any (fun pair => pair.1 == a.val)
    warmSlot := fun a => (EVM.Deployment.initial a.val access).warm }
  return {
    frame := ⟨target,target,sender,value,data,gas - base,false⟩
    opening := some entry
    fee := some price
    access := access }

def free (i : Request) : Prop := i.frame.value = 0 ∧ i.fee = none

/-- Charge before value transfer. A funded request represents a whole
    transaction, with a fresh opening and the EOA as sender. -/
def payable (i : Request) (j : State) : Prop :=
  match i.fee with
  | none => i.frame.value ≤ j.ledger.balance i.frame.sender ∧
      (i.frame.readOnly = true → i.frame.value = 0)
  | some price =>
      i.keep = true ∧ i.opening.isSome = true ∧ i.frame.readOnly = false ∧
      i.frame.codeAt = i.frame.owner ∧ Calls.precompile i.frame.sender = false ∧
      Calls.precompile i.frame.owner = false ∧ j.ledger.code i.frame.sender = [] ∧
      i.limit < 2^64 ∧ price < EVM.modulus ∧
      i.limit * price + i.frame.value ≤ j.ledger.balance i.frame.sender

instance (i : Request) (j : State) : Decidable (i.payable j) := by
  unfold payable
  split <;> infer_instance

theorem free.payable {i : Request} (h : i.free) (j : State) : i.payable j := by
  simp [Request.payable,h.1,h.2]

/-- The sender remains live even after spending all available ETH.
    As in ValueReplay the nonce field is only a liveness marker. -/
def before (i : Request) (j : State) : State :=
  let s := i.enter j
  let sender := i.frame.sender
  {s with ledger := {s.ledger with
    balance := match i.fee with
      | none => s.ledger.balance
      | some price =>
        let upfront := i.limit * price
        fun a => if a = sender then s.ledger.balance a - upfront else s.ledger.balance a
    nonce := match i.fee with
      | none => s.ledger.nonce
      | some _ => fun a => if a = sender then 1 else s.ledger.nonce a}}

def credit (i : Request) (j : State) : State :=
  let s := i.before j
  {s with ledger := s.ledger.transfer i.frame.sender i.frame.owner i.frame.value}

/-- Recompute from the actual outcome. Reverted SSTOREs contribute no
    refund, while remaining frame gas is returned even on REVERT. -/
def used (i : Request) (o : Outcome) (post : State) : Nat :=
  let gross := i.limit - o.gasLeft
  gross - EVM.Storage.cappedRefund gross post.ledger.state.refund

def settle (i : Request) (j : State) (o : Outcome) : State :=
  let post := if i.keep then o.finish (i.before j) else i.before j
  {post with ledger := {post.ledger with
    balance := match i.fee with
      | none => post.ledger.balance
      | some price =>
        let refund := (i.limit - i.used o post) * price
        fun a => if a = i.frame.sender then post.ledger.balance a + refund
          else post.ledger.balance a}}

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

/-- Gas settlement affects ETH balances only. Consumers proving properties
    of code or storage use the same commitment condition as frame replay. -/
theorem settled (i : Request) (j : State) (o : Outcome) :
    (i.settle j o).ledger.code = (if i.keep then o.finish (i.enter j) else i.enter j).ledger.code ∧
    (i.settle j o).ledger.state.current =
      (if i.keep then o.finish (i.enter j) else i.enter j).ledger.state.current := by
  cases keep : i.keep <;> cases ok : o.exit.success <;>
    simp [settle, Attempt.finish, before, keep, ok]

theorem installed {i : Request} {j : State} {o : Outcome}
    (ran : run (i.credit j) i.frame = some o) : (i.settle j o).ledger.code = j.ledger.code := by
  have next := (watchRun (protect := fun _ _ _ => True) (by intros; trivial) (i.images j) ran).2.2
  rw [(i.settled j o).1]
  unfold Attempt.finish
  split
  · split
    · exact next
    · exact (i.opened j).1
  · exact (i.opened j).1

theorem stored (i : Request) (j : State) (o : Outcome) :
    (i.record j o).after.current = (i.settle j o).ledger.state.current i.frame.owner := by
  rw [(i.settled j o).2]
  cases keep : i.keep <;> cases ok : o.exit.success <;>
    simp [RecordedCall.after, record, project, Attempt.finish, keep, ok, i.slots, (i.opened j).2]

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
