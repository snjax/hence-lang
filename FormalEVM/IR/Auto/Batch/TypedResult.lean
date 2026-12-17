import FormalEVM.IR.Auto.Batch.Realized
import FormalEVM.DSL.Bounded
import FormalEVM.DSL.Source

/-! Rich ABI results for local histories. Fixed.Header supplies the input
    layout for dispatch. Only ResultABI specifies the output on these rows.
    In particular a dynamic reader uses Program.read, not a fabricated
    scalar method in the underlying contract. -/
namespace FormalEVM.IR.Auto.Batch.Leaf
open DSL.Fixed Surface World World.Execution

inductive ResultABI
  | bytes32 (src : DSL.Source.Program)
  | unit (src : DSL.Bounded.Program)
  | text (src : DSL.Bounded.Program)

/-- Canonical ABI return for a single bounded string (capacity up to 64).
No trailing empty word at length zero or 32. -/
def stringBytes (bs : Bytes) : Bytes :=
  let head := EVM.write 32 32 ++ EVM.write 32 bs.length
  let first := head ++ EVM.write 32 (DSL.Bounded.number 32 bs)
  if bs.length = 0 then head
  else if 32 < bs.length then first ++ EVM.write 32 (DSL.Bounded.number 32 (bs.drop 32))
  else first

def request (h : Header) := {h with outputs := []}

def ResultABI.declared (r : ResultABI) (spec : DSL.Contract) (h : Header) : Prop :=
  match r with
  | .bytes32 src =>
    spec = src.contract ∧ (spec.method h.name).bind (fun m =>
      if src.output m.toSignature == "bytes32" && m.output == .uint then
        (header? m.toSignature).map request
      else none) = some h
  | .unit src =>
    spec = src.runtime ∧ (spec.method h.name).bind (fun m =>
      if m.output == .unit && src.abi.functions.find? (·.name == h.name) == some m.toSignature
      then (header? {m.toSignature with output := .uint}).map request else none) = some h
  | .text src =>
    spec = src.runtime ∧ h = ⟨h.name,[],[],true⟩ ∧
      src.abi.functions.find? (·.name == h.name) = some ⟨h.name,[],.string,.view⟩

def ResultABI.admits (r : ResultABI) (spec : DSL.Contract) (h : Header) (ctx : DSL.Context)
    (ans : Result) (out : Nat → Bytes) : Prop :=
  match r with
  | .bytes32 _ => out = EVM.write 32 ∧ spec.admits h.name ctx [] ans.1 ans.2
  | .unit _ => out = (fun _ => []) ∧ spec.admits h.name ctx [] ans.1 ans.2
  | .text src => ∃ bs, src.read h.name ctx.read bs ans.2 ∧ bs.length ≤ 64 ∧
      ans.1 = ⟨.success 0,[]⟩ ∧ out = (fun _ => stringBytes bs)

structure Special {Scope} (p : Profile Scope) where
  entry : Header
  abi : ResultABI
  declared : abi.declared p.spec entry
  checked : ∀ (j : State) (f : Frame),
    Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = p.code →
    let i := Pure.input f
    i.value = 0 → 4 + 32*entry.layout.length ≤ i.data.length →
    Region.sig i = EVM.methodID entry.canonical → entry.accepts (params entry i) = true →
    ∀ live s, p.repr live s (project j f.owner) → ∃ ans out,
      abi.admits p.spec entry
        {sender := f.sender.val, args := params entry i, read := s, static := f.readOnly} ans out ∧
      Receipt (p.repr live) (p.events (context j f) (project j f.owner)) out p.cap j f s ans

end FormalEVM.IR.Auto.Batch.Leaf
