import FormalEVM.IR.Auto.ServiceTimedPath
import FormalEVM.IR.Auto.ServiceInteraction

/-! Each guard path is replayed once. Its price is a compiler proposal
    checked against the code, including shared fragments and jumps. -/
namespace FormalEVM.IR.Auto.ServiceTrades
open EVM World.Execution ServiceReplay

abbrev GuardCosts := List (Nat × Nat)

def guardCost (costs : GuardCosts) (pc : Nat) := (costs.lookup pc).getD 0

def Guarded (r : Route) (code : Bytes) (reject fee : Nat) : Prop :=
  ∀ d : Snapshot, TimedPath code d ⟨r.start,[],[]⟩ (r.valid d) r.acquire reject (r.stack d) fee

def Fallback (code : Bytes) (receiver acquire reject fee : Nat) : Prop :=
  ∀ (d : Snapshot) (tag : Nat),
    TimedPath code d ⟨receiver,[tag],[]⟩ (0 < d.input.value) acquire reject [1,d.caller] fee

structure Priced (code : Bytes) (receiver reject : Nat) (rs : List Route)
    (locks : ServiceReserve.Sites) (costs : GuardCosts) : Prop where
  paths : ∀ r ∈ rs, Guarded r code reject (guardCost costs r.start)
  receive : Fallback code receiver (locks .ethToToken .input).acquire reject (guardCost costs receiver)

end FormalEVM.IR.Auto.ServiceTrades
