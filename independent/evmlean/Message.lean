import Static
import Stateful

/-!
A zero-value Cancun message to a non-precompile, including the execution
and rollback rules of EVMLean's Ξ and Θ. The callee may write storage.
-/
namespace FormalEVM.Bridge.Slots.Message
open Ethereum (UInt256 State AccountMap AccountAddress Substate ExecutionEnv)
open FormalEVM.EVM

structure Request where
  accounts : AccountMap
  journal : Substate
  source : AccountAddress
  target : AccountAddress
  gas : UInt256
  raw : ByteArray
  depth : Fin 1025
  block : Ethereum.BlockEnv
  tx : Ethereum.TransactionEnv
  perm : Bool

abbrev Exit := Except Ethereum.EVM.ExecutionException
  (Ethereum.ExecutionResult (AccountMap × UInt256 × Substate))
abbrev Reply := AccountMap × UInt256 × Substate × Bool × ByteArray

def Request.environment (q : Request) (code : Bytes) : ExecutionEnv :=
  {codeOwner := q.target, source := q.source, weiValue := ⟨0⟩, calldata := q.raw,
   code := Pure.packed code, depth := q.depth, perm := q.perm, block := q.block, tx := q.tx}

def Request.start (q : Request) (code : Bytes) : State :=
  {(default : State) with
    accountMap := q.accounts, substate := q.journal,
    executionEnv := q.environment code, machineState.gasAvailable := .ofUInt256 q.gas}

def Request.xi (q : Request) (code : Bytes) : Exit :=
  Ethereum.EVM.Ξ .cancun q.accounts q.gas q.journal (q.environment code)

def Request.send (q : Request) : Reply :=
  Ethereum.EVM.Θ .cancun q.accounts q.journal q.source q.target
    (Ethereum.toExecute .cancun q.accounts q.target)
    q.gas ⟨0⟩ ⟨0⟩ q.raw q.depth q.block q.tx q.perm

def Request.localRun (q : Request) (code : Bytes) : Storage.Outcome :=
  let s := q.start code
  Storage.run code (Pure.input s) (env s) q.gas.toNat (project s)

/-- Both results are fixed, including the exact rollback journal. The
    successful state is linked to each word, log and gas refund in the
    frame result. Outside also covers the caller's transient storage. -/
def Settles (q : Request) (code : Bytes) (r : Storage.Outcome) : Prop :=
  match r.1 with
  | .unsupported => False
  | .exception =>
    r.2 = project (q.start code) ∧
    (q.xi code = .error .OutOfGass ∨ q.xi code = .error .StaticModeViolation) ∧
    q.send = (q.accounts, ⟨0⟩, q.journal, false, .empty)
  | .done true data left =>
    r.2 = project (q.start code) ∧ ∃ g,
      g.toNat = left ∧ q.xi code = .ok (.revert g (Pure.packed data)) ∧
      q.send = (q.accounts, g, q.journal, false, Pure.packed data)
  | .done false data left => ∃ t : State,
    gas t = left ∧ Outside (q.start code) t ∧ Mirror t r.2 ∧
    Pure.Installed t.accountMap q.target code ∧
    q.xi code = .ok (.success
      (t.accountMap, t.machineState.gasAvailable.toUInt256, t.substate) (Pure.packed data)) ∧
    q.send = (t.accountMap, t.machineState.gasAvailable.toUInt256, t.substate, true, Pure.packed data)

variable {q : Request} {code : Bytes} {r : Storage.Outcome}

private def settle (q : Request) (endState : Exit) : Reply :=
  match endState with
  | .error _ => (q.accounts, ⟨0⟩, q.journal, false, .empty)
  | .ok (.revert g data) => (q.accounts, g, q.journal, false, data)
  | .ok (.success (σ,g,A) data) =>
      if σ == ∅ then (q.accounts, g, q.journal, false, data) else (σ, g, A, true, data)

private theorem send_eq (h : Pure.Installed q.accounts q.target code) :
    q.send = settle q (q.xi code) := by
  obtain ⟨a, found, _⟩ := h.found
  rw [Request.send, h.resolve, Ethereum.EVM.Θ]
  dsimp only
  simp only [found, Pure.noCredit found]
  cases src : q.accounts.get? q.source <;> try simp only [Pure.noDebit src]
  all_goals
    change (let (σ,g,A,data) := match q.xi code with
      | .error _ => (∅, (⟨0⟩ : UInt256), q.journal, ByteArray.empty)
      | .ok (.revert g data) => (∅, g, q.journal, data)
      | .ok (.success (σ,g,A) data) => (σ,g,A,data)
      (if σ == ∅ then q.accounts else σ, g, if σ == ∅ then q.journal else A,
        if σ == ∅ then false else true, data)) = _
    cases e : q.xi code with
    | error => rfl
    | ok out =>
      cases out with
      | revert => rfl
      | success values data =>
        obtain ⟨σ,g,A⟩ := values
        simp only [settle]
        split <;> rfl

private theorem stillInstalled {t : State} {st : Storage.State}
    (h : Pure.Installed q.accounts q.target code)
    (outer : Outside (q.start code) t) (after : Mirror t st) :
    Pure.Installed t.accountMap q.target code := by
  obtain ⟨a, start, data⟩ := h.found
  obtain ⟨b, final⟩ := after.existsOwner
  rw [outer.env] at final
  have eq := outer.metadata a b start final
  refine ⟨h.ordinary,b,final,?_⟩
  exact (congrArg (fun x : Ethereum.Account => x.code.data.toList) eq).trans data

theorem transport (h : Pure.Installed q.accounts q.target code)
    (linked : Matches (q.start code) (project (q.start code)) r
      (reference (q.start code) (q.gas.toNat+1))) : Settles q code r := by
  have send := send_eq h
  unfold reference at linked
  rcases r with ⟨res,post⟩
  cases res
  case unsupported => exact False.elim linked
  case exception =>
    obtain ⟨back,err⟩ := linked
    have fail : q.xi code = .error .OutOfGass ∨ q.xi code = .error .StaticModeViolation := by
      rw [Request.xi,Ethereum.EVM.Ξ]
      simp only [Bind.bind,Except.bind]
      rcases err with e|e <;> simp only [Request.start] at e <;> rw [e] <;> simp
    refine ⟨back,fail,?_⟩
    rw [send]
    rcases fail with e|e <;> rw [e] <;> rfl
  rename_i rev data left
  cases rev
  · obtain ⟨t,bytes,ok,output,remaining,outer,after⟩ := linked
    have active := stillInstalled h outer after
    have finish : q.xi code = .ok (.success
        (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate) (Pure.packed data)) := by
      rw [Request.xi,Ethereum.EVM.Ξ]
      simp only [Bind.bind,Except.bind]
      simp only [Request.start] at ok
      rw [ok, Pure.packed_eq output]
    refine ⟨t,remaining,outer,after,active,finish,?_⟩
    rw [send,finish,settle,ite_eq_right (by rw [Pure.inhabited active]; decide)]
  · obtain ⟨back,g,bytes,ok,output,remaining⟩ := linked
    have finish : q.xi code = .ok (.revert g (Pure.packed data)) := by
      rw [Request.xi,Ethereum.EVM.Ξ]
      simp only [Bind.bind,Except.bind]
      simp only [Request.start] at ok
      rw [ok, Pure.packed_eq output]
    refine ⟨back,g,remaining,finish,?_⟩
    rw [send,finish]
    rfl

theorem Request.entry (small : q.raw.data.toList.length < modulus) (code : Bytes) :
    Pure.Entry code (q.start code) := ⟨Pure.packed_list _,rfl,rfl,small⟩

theorem execute (proof : Equivalent code) (h : Pure.Installed q.accounts q.target code)
    (small : q.raw.data.toList.length < modulus) : Settles q code (q.localRun code) := by
  obtain ⟨a, found, _⟩ := h.found
  exact transport h (proof _ _ (Request.entry small code)
    (projected ⟨a,found⟩) _ (Nat.lt_succ_self _))

/-- An entire other account is protected. This includes its code, ordinary
    storage, transient lock and balance, even if the child fails. -/
theorem Settles.other (closed : Settles q code r) (a : AccountAddress) (ne : a ≠ q.target) :
    q.send.1.get? a = q.accounts.get? a := by
  rcases r with ⟨res, st⟩
  match res with
  | .unsupported => exact False.elim closed
  | .exception => rw [closed.2.2]
  | .done true .. =>
    obtain ⟨_,_,_,_,out⟩ := closed
    rw [out]
  | .done false .. =>
    obtain ⟨t,_,outside,_,_,_,out⟩ := closed
    rw [out]
    exact outside.other a ne

theorem Settles.installed (closed : Settles q code r)
    (h : Pure.Installed q.accounts q.target code) :
    Pure.Installed q.send.1 q.target code := by
  rcases r with ⟨res, st⟩
  match res with
  | .unsupported => exact False.elim closed
  | .exception => rw [closed.2.2]; exact h
  | .done true .. =>
    obtain ⟨_,_,_,_,out⟩ := closed
    rw [out]; exact h
  | .done false .. =>
    obtain ⟨t,_,_,_,active,_,out⟩ := closed
    rw [out]; exact active

theorem Settles.another (closed : Settles q code r)
    {a : AccountAddress} {other : Bytes} (ne : a ≠ q.target)
    (h : Pure.Installed q.accounts a other) : Pure.Installed q.send.1 a other := by
  obtain ⟨b,found,ready⟩ := h.found
  exact ⟨h.ordinary,b,(closed.other a ne).trans found,ready⟩

end FormalEVM.Bridge.Slots.Message
