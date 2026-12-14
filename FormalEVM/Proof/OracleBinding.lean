import FormalEVM.Proof.OracleLibrary

namespace FormalEVM.Proof.OracleClient
open World World.Execution LibraryClient DSL.Forward
set_option maxRecDepth 7500
set_option maxHeartbeats 800000

/-- Elaboration of a library import inherits the selected method's formula. -/
def resolve (s : Spec) (r : LibraryABI.Row) : Spec :=
  {s with promise := some r.method.result}

def Response (s : Spec) (a : Address) (r : LibraryABI.Row) (j : State)
    (f : Frame) (out : Outcome) : Prop :=
  Refines s a j f out ∧
  out.pending.ledger = j.ledger ∧ (∀ o ∈ out.observed, o.frame.readOnly = true) ∧
  ∀ data, out.exit = .returned data →
    ∃ n, n < 2^256 ∧ data = EVM.write 32 n ∧
      r.method.result.eval {args := [x (Pure.input f), y (Pure.input f)]} = some n

/-- The installed client has the public DSL semantics and, on success,
    returns the value of that very library expression on the caller's words.
    No premise on the result or definedness of a remote execution. -/
structure Implements (s : Spec) (a : Address) (r : LibraryABI.Row)
    (rt libRT : Bytes) : Prop where
  execute : ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = rt → j.ledger.code a = libRT →
    ∃ out, run j f = some out ∧ Response s a r j f out

structure Bound (raw src : List Nat) (a : Address) (init rt libInit libRT : Bytes)
    (sig base total libBase libTotal : Nat) : Prop where
  checked : ∃ (s : Spec) (lib : DSL.Contract) (early unknown : EVM.Input → Nat)
      (rs : List LibraryABI.Row) (r : LibraryABI.Row),
    (DSL.Forward.parse raw).toOption = some s ∧ DSL.BinarySource.Translation src lib ∧
    s.target = lib.name ∧ s.promise = none ∧ s.method = r.method.name ∧
    r ∈ rs ∧ r.method ∈ lib.methods ∧ r.id = sig ∧
    Delivery raw a init rt sig base total false ∧
    LibraryABI.Certified lib libInit libRT libBase libTotal early unknown rs ∧
    Calls.precompile a = false ∧ Implements s a r rt libRT

theorem bind {raw src : List Nat} {a : Address} {init rt libInit libRT : Bytes}
    {sig base total libBase libTotal : Nat} {early unknown : EVM.Input → Nat}
    {rs : List LibraryABI.Row} {s : Spec} {lib : DSL.Contract} {r : LibraryABI.Row}
    (client : Delivery raw a init rt sig base total false)
    (cert : LibraryABI.Certified lib libInit libRT libBase libTotal early unknown rs)
    (source : (DSL.Forward.parse raw).toOption = some s)
    (parsed : DSL.BinarySource.Translation src lib)
    (target : s.target = lib.name) (member : r ∈ rs) (method : s.method = r.method.name)
    (valid : ((resolve s r).contract a.val).valid = true)
    (native : Calls.precompile a = false) :
    Bound raw src a init rt libInit libRT sig base total libBase libTotal := by
  obtain ⟨t,parsedT,_,mode,id,bytes,_,check⟩ := client.verified
  have same := Option.some.inj (parsedT.symm.trans source)
  subst t
  have absent := Option.not_isSome_iff_eq_none.mp (by simp [mode] : ¬s.promise.isSome = true)
  have inside : r.method ∈ lib.methods := cert.cover ▸ List.mem_map_of_mem member
  have named : r.id = sig := by
    rw [← id,← (cert.checked r member).selectorID]
    simp [selector,DSL.Signature.canonical,Spec.signature,(cert.checked r member).args,method]
  refine ⟨s,lib,early,unknown,rs,r,source,parsed,target,absent,method,member,inside,named,
    client,cert,native,⟨?_⟩⟩
  subst sig rt
  intro j f ordinary loaded installed
  obtain ⟨out,ran,strong⟩ := linked (j := j) (f := f) valid ordinary loaded cert
    member method.symm rfl installed native
  have totalRun : Total (scope (selector s) a j f) machine.step := by
    rintro st g ⟨h,rfl,rfl⟩
    obtain ⟨_,b,ranChild,_⟩ := strong.observation h
    exact ⟨b,rfl,ranChild⟩
  obtain ⟨o,runs,spec⟩ := check j f ordinary loaded totalRun (by
    simp [Spec.dependency,absent,Assumptions])
  have eq := Option.some.inj (runs.symm.trans ran)
  subst o
  exact ⟨out,ran,spec,spec.isolated.1,spec.isolated.2,fun _ ret => strong.returned ret⟩

end FormalEVM.Proof.OracleClient
