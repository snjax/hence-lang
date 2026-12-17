import FormalEVM.IR.Auto.Batch.PairProxyDelivery
import FormalEVM.EVM.CreateAddress

/-! Consecutive zero-value CREATE transactions followed by the proxy journal.
    Use a fresh network with a supplied initial sender nonce. As in ProjectReplay,
    the envelopes and ability to pay fees are given. The result uses the actual
    persistent state of both implementations in every proxy call. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World World.Execution

structure Seed where
  now : Fin EVM.modulus
  gas : Nat
  data : EVM.Bytes

def Seed.request (seed : Seed) (sender target : Address) : Creation.Request :=
  ⟨seed.now,sender,target,0,seed.gas,[]⟩

structure Launch where
  nonce : Nat
  first : Seed
  second : Seed

def Launch.Placement (l : Launch) (sc : Scenario) : Prop :=
  EVM.Create.Sequence sc.request.sender l.nonce sc.config.first sc.config.second sc.request.addr ∧
  10 < sc.request.sender.val ∧ l.first.now ≤ l.second.now ∧ l.second.now ≤ sc.request.now ∧
  sc.request.value = 0 ∧ sc.request.access = []

instance (l : Launch) (sc : Scenario) : Decidable (l.Placement sc) := by
  unfold Launch.Placement EVM.Create.Sequence
  infer_instance

/-- Fresh implementation accounts retain their constructor writes. The sender
    has consumed three consecutive nonces by the start of the proxy frame. -/
def Launch.ledger (l : Launch) (sc : Scenario) (x y : Storage.State) : Calls.Ledger Accounts :=
  let start : Calls.Ledger Accounts :=
    {state := {}, nonce := fun a => if a = sc.request.sender then l.nonce + 3 else 0}
  let a := Creation.activate sc.config.first sc.first x start {}
  (Creation.activate sc.config.second sc.second y a.ledger {}).ledger

def Launch.prepare (l : Launch) (sc : Scenario) (a b : EVM.Bytes) : Option (Calls.Ledger Accounts) :=
  if l.Placement sc then
    match Creation.run (a ++ l.first.data) (l.first.request sc.request.sender sc.config.first),
          Creation.run (b ++ l.second.data) (l.second.request sc.request.sender sc.config.second) with
    | .created one x _, .created two y _ =>
      if one = sc.first ∧ two = sc.second then some (l.ledger sc x y) else none
    | _, _ => none
  else none

def Launch.Origin (l : Launch) (sc : Scenario) (a b : EVM.Bytes) (peers : Calls.Ledger Accounts) :=
  l.Placement sc ∧ ∃ x y u v,
    Creation.run (a ++ l.first.data) (l.first.request sc.request.sender sc.config.first) =
      .created sc.first x u ∧
    Creation.run (b ++ l.second.data) (l.second.request sc.request.sender sc.config.second) =
      .created sc.second y v ∧
    peers = l.ledger sc x y

/-- Use the resulting ledger in the continuation, never a second supplied set
    of account images. The delegate and constructor checks are unchanged. -/
def Launch.Checked (l : Launch) (sc : Scenario) (a b : EVM.Bytes)
    (p : Calls.Ledger Accounts → Prop) :=
  ∃ peers, l.Origin sc a b peers ∧ p peers

theorem Launch.checked {l : Launch} {sc : Scenario} {a b : EVM.Bytes}
    {f : Calls.Ledger Accounts → Bool} {p : Calls.Ledger Accounts → Prop}
    (ok : (l.prepare sc a b).any f = true)
    (continuation : ∀ peers, f peers = true → p peers) : l.Checked sc a b p := by
  unfold prepare at ok
  split at ok
  next place =>
    split at ok
    next one x u two y v first second =>
      split at ok
      next images =>
        obtain ⟨rfl,rfl⟩ := images
        exact ⟨_,⟨place,x,y,u,v,first,second,rfl⟩,continuation _ ok⟩
      next => contradiction
    next => contradiction
  next => contradiction

end FormalEVM.IR.Auto.Batch.PairProxy
