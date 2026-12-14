import PoolClosed
import Message

/-! Wrap the whole pool in EVMLean's Ξ and Θ. This is the zero-value,
    non-precompile message boundary. Depth checks and value transfer of a
    calling opcode, and transaction intrinsic gas, happen outside it. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State UInt256)
open FormalEVM.EVM
open FormalEVM.V1 (code StorageRep)
open Slots.Message (Request Exit Reply)
set_option maxRecDepth 17000
set_option maxHeartbeats 1200000

variable {q : Request} {out : Result} {z : DSL.State}

def exit (out : Result) : Exit := do
  let r ← out
  match r with
  | .success t d => .ok (.success (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate) d)
  | .revert g d => .ok (.revert g d)

def response (q : Request) (out : Result) : Reply :=
  match out with
  | .error _ => (q.accounts,⟨0⟩,q.journal,false,.empty)
  | .ok (.revert g d) => (q.accounts,g,q.journal,false,d)
  | .ok (.success t d) => (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate,true,d)

theorem xi (q : Request) : q.xi code =
    exit (reference (q.start code) (q.gas.toNat+1)) := by
  rw [Request.xi,Ethereum.EVM.Ξ]
  rfl

theorem Closed.response (h : Closed out) (q : Request) :
    Slots.Message.settle q (exit out) = Pool.response q out := by
  cases out with
  | error => rfl
  | ok result =>
    cases result with
    | revert => rfl
    | success t data =>
      change (if t.accountMap == ∅ then _ else _) = _
      rw [ite_eq_right (by rw [Pure.inhabited h.2.first]; decide)]
      rfl

/-- The gas budget is exactly the callee's budget passed to Ξ.
    Any failure (including after one successful transfer) restores
    the entire input account map and journal. -/
theorem message (installed : Pure.Installed q.accounts q.target code)
    (small : q.raw.data.toList.length < modulus) (mounted : Mounted (q.start code))
    (rep : StorageRep (Slots.project (q.start code)) z)
    (boundA : z (.scalar "reserveA") ≤ 10^24) (boundB : z (.scalar "reserveB") ≤ 10^24) :
    let s := q.start code
    let out := reference s (q.gas.toNat+1)
    Classified s (Slots.project s) z out ∧ Closed out ∧
    q.xi code = exit out ∧ q.send = response q out := by
  obtain ⟨a,found,_⟩ := installed.found
  have mirror : Slots.Mirror (q.start code) (Slots.project (q.start code)) :=
    Slots.projected ⟨a,found⟩
  have classified := complete (Request.entry small code) (n:=q.gas.toNat+1)
    (Nat.lt_succ_self _) mirror mounted rep boundA boundB
  have closed := classified.closed mirror mounted
  refine ⟨classified,closed,xi q,?_⟩
  rw [Slots.Message.send_eq installed,xi,closed.response]

end FormalEVM.Bridge.ERC20.Pool
