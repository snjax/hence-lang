import FormalEVM.DSL.Cell
import FormalEVM.Proof.Deployment
import FormalEVM.World.Surface

namespace FormalEVM.Proof.Cell
open EVM

/-- A single slot is owned by this contract. All other physical slots are
    preserved, including any space reserved for a future version. -/
def Represents (slot : String) (s : Storage.State) (z : DSL.State) :=
  s.current 0 = z (.scalar slot) ∧ s.current 0 < modulus

/-- Unused slots are framed. The rest of the receipt, including refunds,
    warmth and exact remaining gas, is checked by a separate equality. -/
def Observes (slot : String) (s : Storage.State) (o : DSL.Outcome) (z : DSL.State)
    (gas bound : Nat) (receipt : Storage.Outcome) : Prop :=
  (∀ k, k ≠ 0 → receipt.2.current k = s.current k) ∧
  match receipt.1 with
  | .unsupported => False
  | .exception => receipt.2 = s ∧ (gas < bound ∨ o.result = .failure .staticViolation)
  | .done true data _ =>
      receipt.2 = s ∧ data = [] ∧
        (o.result = .failure .empty ∨ o.result = .failure .staticViolation)
  | .done false data _ =>
      Represents slot receipt.2 z ∧ ∃ n, o.result = .success n ∧ data = write 32 n

/-- For every typed call, the DSL transition exists and is unique. Its
    result and state explain any funded completion. The exception case is
    bounded uniformly, including the cold zero-to-nonzero SSTORE. -/
def Refines (c : DSL.Contract) (slot : String) (rt : Bytes) (fee : Nat) : Prop :=
  ∀ (i : Input) (e : Storage.Env) (gas : Nat) (s : Storage.State) (z : DSL.State)
    (method : DSL.Signature), e.caller < 2^160 → Represents slot s z →
    World.Surface.Decodes c method i →
    ∃ (o : DSL.Outcome) (next : DSL.State),
      (∀ out state, c.admits method.name
        {args := World.Surface.args method i, sender := e.caller, read := z, static := e.static}
        [] out state ↔ out = o ∧ state = next) ∧ o.trace = [] ∧
      Observes slot s o next gas (22199+fee) (Storage.run rt i e gas s)

end FormalEVM.Proof.Cell
