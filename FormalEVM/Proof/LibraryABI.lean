import FormalEVM.Proof.InlineResult
import FormalEVM.Proof.Deployment
import FormalEVM.World.Surface

/-! A stateless library has two interfaces. The bytes of an embedded
    expression and the public entry point must implement the same method.
    Rows record the externally checkable prices, not a proposed dispatcher. -/
namespace FormalEVM.Proof.LibraryABI
open EVM World.Surface

structure Row where
  method : DSL.Method
  id : Nat
  success : Nat
  failure : Nat
  fragment : Bytes
  plain : Bool
  fee : Nat
  peak : Nat

def find : List Row → Nat → Option Row
  | [], _ => none
  | r::rs, id => if id = r.id then some r else find rs id

def allowed (i : Input) := i.value = 0 ∧ 68 ≤ i.data.length

instance (i : Input) : Decidable (allowed i) := by unfold allowed; infer_instance

def charge (r : Row) (i : Input) : Bill :=
  match output r.method i with
  | some n => ⟨r.success,false,write 32 n⟩
  | none => ⟨r.failure,true,[]⟩

def invoice (rs : List Row) (invalid unknown : Input → Nat) (i : Input) : Bill :=
  if allowed i then
    match find rs (read 4 i.data) with
    | some r => charge r i
    | none => ⟨unknown i,true,[]⟩
  else ⟨invalid i,true,[]⟩

structure Entry (c : DSL.Contract) (rs : List Row) (r : Row) : Prop where
  effect : r.method.mutability = .pure
  args : r.method.inputs = [.uint,.uint]
  ret : r.method.output = .uint
  selectorID : methodID r.method.toSignature.canonical = r.id
  identified : find rs r.id = some r
  formula : InlineResult r.plain r.method r.fragment r.fee r.peak
  relation : ∀ i (ctx : DSL.Context), ctx.args = [x i,y i] →
    DSL.Ty.address.fits ctx.sender = true → ∀ out s,
    c.admits r.method.name ctx [] out s ↔ out = DSL.Outcome.ofValue (output r.method i) ∧ s = ctx.read

structure Certified (c : DSL.Contract) (init rt : Bytes)
    (base total : Nat) (invalid unknown : Input → Nat) (rs : List Row) : Prop where
  valid : c.valid = true
  creation : Deployment.Price c init rt base total
  cover : rs.map Row.method = c.methods
  checked : ∀ r ∈ rs, Entry c rs r
  actual : ∀ i gas, run rt i gas = (invoice rs invalid unknown i).settle gas

variable {c : DSL.Contract} {init rt : Bytes} {base total : Nat} {invalid unknown : Input → Nat}
    {rs : List Row} {r : Row} {i : Input}

theorem Entry.decodes (h : Entry c rs r) (i : Input) :
    Matches r.method.toSignature i ↔ allowed i ∧ read 4 i.data = r.id := by
  have fit (n : Nat) : DSL.Ty.uint.fits (read 32 (i.data.drop n)) = true :=
    decide_eq_true (read_lt 32 _)
  simp [Matches,allowed,World.Surface.args,h.args,h.selectorID,World.Surface.words,DSL.Signature.accepts,fit,and_assoc]

theorem found (ok : find rs (read 4 i.data) = some r) :
    r ∈ rs ∧ read 4 i.data = r.id := by
  induction rs with
  | nil => contradiction
  | cons a rest ih =>
    rw [find] at ok
    split at ok
    next h => cases Option.some.inj ok; exact ⟨by simp,h⟩
    next => exact ⟨List.mem_cons_of_mem _ (ih ok).1,(ih ok).2⟩

variable (cert : Certified c init rt base total invalid unknown rs)
include cert

theorem Certified.members (sig : DSL.Signature) :
    sig ∈ c.abi.functions ↔ ∃ r ∈ rs, r.method.toSignature = sig := by
  change sig ∈ c.methods.map DSL.Method.toSignature ↔ _
  rw [← cert.cover,List.map_map,List.mem_map]
  rfl

theorem Certified.one (mem : r ∈ rs) (h : Matches r.method.toSignature i) : Single c i := by
  have row := cert.checked _ mem
  have selected := ((row.decodes i).mp h).2
  refine ⟨_,⟨(cert.members _).mpr ⟨r,mem,rfl⟩,h⟩,?_⟩
  intro sig other
  obtain ⟨t,inList,rfl⟩ := (cert.members _).mp other.1
  have target := cert.checked _ inList
  have eq := ((target.decodes i).mp other.2).2
  have same := row.identified
  rw [← selected,eq,target.identified] at same
  cases Option.some.inj same
  rfl

theorem Certified.installed (j : World.Execution.State) (f : World.Frame)
    (native : World.Calls.precompile f.codeAt = false) (code : j.ledger.code f.codeAt = rt) :
    World.Execution.run j f =
      some (World.Pure.expected (invoice rs invalid unknown (World.Pure.input f)) j f.gas) :=
  World.Execution.run_pure native code cert.actual

theorem Certified.closed : Closed c rt := by
  intro j f native code bad
  let i := World.Pure.input f
  have missed : allowed i → find rs (read 4 i.data) = none := by
    intro ok
    cases h : find rs (read 4 i.data) with
    | none => rfl
    | some t =>
      obtain ⟨mem,id⟩ := found h
      exact absurd (cert.one mem (((cert.checked _ mem).decodes i).mpr ⟨ok,id⟩)) bad
  apply refused
  refine ⟨if allowed i then unknown i else invalid i,?_⟩
  rw [cert.installed j f native code]
  change some (World.Pure.expected (invoice rs invalid unknown i) j f.gas) = _
  by_cases h : allowed i
  · rw [invoice,ite_eq_left h,missed h,ite_eq_left h]
    simp [World.Pure.expected]
    split <;> rfl
  · rw [invoice,ite_eq_right h,ite_eq_right h]
    simp [World.Pure.expected]
    split <;> rfl

/-- One observable statement for every admitted call. Revert on an
    undefined result is part of the relation, even with unlimited gas. -/
theorem Certified.method (mem : r ∈ rs) (h : Matches r.method.toSignature i) :
    Single c i ∧
    (∀ gas, run rt i gas = (charge r i).settle gas) ∧
    (∀ (ctx : DSL.Context), ctx.args = World.Surface.args r.method.toSignature i →
      DSL.Ty.address.fits ctx.sender = true → ∀ out s,
      c.admits r.method.name ctx [] out s ↔
        out = DSL.Outcome.ofValue (output r.method i) ∧ s = ctx.read) ∧
    InlineResult r.plain r.method r.fragment r.fee r.peak := by
  have row := cert.checked _ mem
  obtain ⟨ok,id⟩ := (row.decodes i).mp h
  refine ⟨cert.one mem h,?_,?_,row.formula⟩
  · intro gas
    rw [cert.actual,invoice,ite_eq_left ok,id,row.identified]
  · intro ctx args
    unfold World.Surface.args at args
    rw [row.args] at args
    exact row.relation i ctx args

end FormalEVM.Proof.LibraryABI
