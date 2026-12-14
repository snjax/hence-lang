import FormalEVM.EVM.Keccak
import FormalEVM.Proof.Arithmetic

namespace FormalEVM.Proof
open EVM

def x (i : Input) := read 32 (i.data.drop 4)
def y (i : Input) := read 32 (i.data.drop 36)
theorem xWord (i : Input) : x i < modulus := read_lt 32 _
theorem yWord (i : Input) : y i < modulus := read_lt 32 _

def output (m : DSL.Method) (i : Input) := m.outputValue {args := [x i,y i]}

/-- Nonpayable binary uint256 entry. Extra calldata is permitted. -/
def quote (sig : Nat) (m : DSL.Method) (success failure : Nat) (i : Input) : Bill :=
  if i.value = 0 ∧ 68 ≤ i.data.length ∧ read 4 i.data = sig then
    match output m i with
    | some v => ⟨success,false,write 32 v⟩
    | none => ⟨failure,true,[]⟩
  else ⟨failure,true,[]⟩

def gate (sig : Nat) (i : Input) (bad : Nat) :=
  (sig ^^^ (read 32 i.data >>> 224)) ||| (i.value ||| (flag (i.data.length < 68) ||| bad))

theorem check {sig success failure bad result : Nat} {m : DSL.Method} {i : Input}
    (typeOk : m.output = .uint)
    (exactOp : Correct m.result (x i) (y i) bad result) :
    quote sig m success failure i =
      if gate sig i bad = 0 then ⟨success,false,write 32 result⟩ else ⟨failure,true,[]⟩ := by
  unfold quote output DSL.Method.outputValue gate
  rw [typeOk,exactOp]
  simp only [selector, Nat.or_eq_zero_iff, xor_zero, flag_zero, Nat.not_lt]
  by_cases h : bad = 0 <;> simp [h] <;> grind

def boot (rt : Bytes) (cost : Nat) (i : Input) : Bill :=
  if i.value = 0 then ⟨cost,false,rt⟩ else ⟨20,true,[]⟩

/-- Entry-frame certificate. Does not quantify over a compiler or optimizer.
    The ABI selector is a public input, as are the concrete byte lists.
    Boot covers the initcode frame. CREATE overhead and code deposit are separate. -/
structure Binary (c : DSL.Contract) (name : String) (sig : Nat) (init rt : Bytes)
    (creation success failure : Nat) (m : DSL.Method) : Prop where
  valid : c.valid = true
  unique : c.methods = [m]
  canonical : m.toSignature.canonical = name ++ "(uint256,uint256)"
  selectorID : methodID m.toSignature.canonical = sig
  inputs : m.inputs = [.uint,.uint]
  returns : m.output = .uint
  pureMethod : m.mutability = .pure
  deploy : ∀ i gas, run init i gas = (boot rt creation i).settle gas
  call : ∀ i gas, run rt i gas = (quote sig m success failure i).settle gas
  initSpec : ∀ sender, DSL.Ty.address.fits sender = true → ∀ out s,
    c.initializes sender [] out s ↔ out = DSL.Outcome.ofValue (some 0) ∧ s = DSL.empty
  spec : ∀ i (ctx : DSL.Context), ctx.args = [x i,y i] →
    DSL.Ty.address.fits ctx.sender = true → ∀ out s,
    c.admits name ctx [] out s ↔ out = DSL.Outcome.ofValue (output m i) ∧ s = ctx.read

theorem initSpec {c : DSL.Contract} (ok : c.valid = true) (empty : c.creation = [])
    (a : c.addresses = []) (inv : c.invariants = []) (sender : Nat)
    (hs : DSL.Ty.address.fits sender = true) (out : DSL.Outcome) (s : DSL.State) :
    c.initializes sender [] out s ↔ out = DSL.Outcome.ofValue (some 0) ∧ s = DSL.empty := by
  have h : c.initializer.execute {sender := sender} [] =
      some {result := .success 0} := by rw [DSL.Contract.initializer,empty]; rfl
  simp [DSL.Contract.initializes, ok, hs, h, DSL.Plan.realizes, DSL.Equations.nil_iff,
    DSL.Outcome.ofValue, DSL.Contract.stateless_invariant a inv]

theorem spec {c : DSL.Contract} {name : String} {m : DSL.Method}
    (ok : c.valid = true) (lookup : c.method name = some m)
    (a : c.addresses = []) (inv : c.invariants = []) (body : m.body = [])
    (inputs : m.inputs = [.uint,.uint])
    (expr : ∀ (ctx : DSL.Context) u v, m.outputValue {ctx with args := [u,v]} =
      m.outputValue {args := [u,v]}) (i : Input) (ctx : DSL.Context) (args : ctx.args = [x i,y i])
    (hs : DSL.Ty.address.fits ctx.sender = true) (out : DSL.Outcome) (s : DSL.State) :
    c.admits name ctx [] out s ↔ out = DSL.Outcome.ofValue (output m i) ∧ s = ctx.read := by
  have ha : m.toSignature.accepts ctx.args = true := by
    simp [DSL.Signature.accepts, args, inputs, DSL.Ty.fits,
      show x i < 2^256 from xWord i, show y i < 2^256 from yWord i]
  rw [DSL.Contract.stateless_pure_iff ok lookup body ha hs a inv]
  have value : m.outputValue {ctx with responses := []} = output m i := by
    have e : ({ctx with responses := []} : DSL.Context) =
        {ctx with responses := [], args := [x i,y i]} := by simp [args]
    rw [e]
    exact expr {ctx with responses := []} (x i) (y i)
  rw [value]

end FormalEVM.Proof
