import FormalEVM.World.ExecutionStorage
import FormalEVM.EVM.Keccak
import FormalEVM.DSL.Semantics

/-! The external boundary of a nonpayable, static-word ABI. No compiler,
selector table, storage layout, method enumeration or protocol invariant. -/
namespace FormalEVM.World.Surface
open Execution Calls

def words (i : EVM.Input) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, off => EVM.read 32 (i.data.drop off) :: words i n (off + 32)

def args (s : DSL.Signature) (i : EVM.Input) := words i s.inputs.length 4

/-- A complete static head is required. Extra trailing bytes are ignored. -/
def Matches (s : DSL.Signature) (i : EVM.Input) : Prop :=
  i.value = 0 ∧ 4 + 32 * s.inputs.length ≤ i.data.length ∧
  EVM.read 4 i.data = EVM.methodID s.canonical ∧ s.accepts (args s i) = true

def Decodes (c : DSL.Contract) (s : DSL.Signature) (i : EVM.Input) : Prop :=
  s ∈ c.abi.functions ∧ Matches s i

def Single (c : DSL.Contract) (i : EVM.Input) : Prop :=
  ∃ s, Decodes c s i ∧ ∀ t, Decodes c t i → s = t

def Refused (j : State) (f : Frame) : Prop :=
  run j f = some ⟨j,.exception,0,[]⟩ ∨
  ∃ paid ≤ f.gas, run j f = some ⟨j,.reverted [],f.gas-paid,[]⟩

/-- No malformed frame can return successfully, emit effects or call a child.
The quantifiers cover arbitrary gas, caller, static mode and entry journal. -/
def Closed (c : DSL.Contract) (runtime : EVM.Bytes) : Prop :=
  ∀ (j : State) (f : Frame), precompile f.codeAt = false → j.ledger.code f.codeAt = runtime →
    ¬ Single c (Pure.input f) → Refused j f

def Locked (runtime : EVM.Bytes) : Prop :=
  ∀ (j : State) (f : Frame), precompile f.codeAt = false → j.ledger.code f.codeAt = runtime →
    j.ledger.state.transient f.owner 0 ≠ 0 → Refused j f

theorem refused {j : State} {f : Frame}
    (h : ∃ cost, run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩
      else some ⟨j,.reverted [],f.gas-cost,[]⟩) : Refused j f := by
  obtain ⟨cost,h⟩ := h
  split at h
  · exact .inl h
  · exact .inr ⟨cost,by omega,h⟩

theorem closed_iff {c : DSL.Contract} {runtime : EVM.Bytes} :
    Closed c runtime ↔ ∀ (j : State) (f : Frame),
      precompile f.codeAt = false → j.ledger.code f.codeAt = runtime →
      ¬ Refused j f → Single c (Pure.input f) := by
  constructor
  · intro h j f n installed ok
    exact Classical.byContradiction fun bad => ok (h j f n installed bad)
  · intro h j f n installed bad
    exact Classical.byContradiction fun ok => bad (h j f n installed ok)

end FormalEVM.World.Surface
