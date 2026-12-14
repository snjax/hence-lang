import FormalEVM.Proof.LibraryClient
import FormalEVM.Proof.Substitution

namespace FormalEVM.Proof.LibraryClient
open World World.Execution
set_option maxRecDepth 6000

def project (lib : DSL.Contract) (m : DSL.Method) : DSL.Contract :=
  {lib with methods := [m]}

def valueExit (v : Option Nat) : Exit :=
  match v with
  | some n => .returned (EVM.write 32 n)
  | none => .reverted []

def price (ok fail : Nat) (v : Option Nat) := if v.isSome then ok else fail
def access (j : State) (a : Address) := if j.warm a then 100 else 2600
def linkedPrice (j : State) (a : Address) (ok fail : Nat) (v : Option Nat) :=
  access j a + price (ok+108) (fail+107) v

/-- Conditions under which the two placements must agree on the return value.
    All other calls still have a unique result under `report`. -/
def funded (j : State) (f : Frame) (a : Address) (ok fail : Nat) (v : Option Nat) :=
  j.depth + 1 ≤ 1024 ∧ linkedPrice j a ok fail v ≤ f.gas ∧
  price ok fail v ≤ Calls.forwarded (f.gas - 89 - access j a) (f.gas - 89)

def Answer (j : State) (f : Frame) (a : Address) (r : LibraryABI.Row) (v : Option Nat) : Outcome :=
  let p := prepared j f a
  let gas := LibraryCall.grant p a
  ⟨if v.isSome then j.touch a else j,valueExit v,
   f.gas - linkedPrice j a r.success r.failure v,
   [⟨.staticCall,LibraryCall.child p a f.data,valueExit v,gas-price r.success r.failure v⟩]⟩

variable {lib : DSL.Contract} {init rt : Bytes} {base total : Nat} {early unknown : EVM.Input → Nat}
    {rs : List LibraryABI.Row} {r : LibraryABI.Row} {j : State} {f : Frame} {a : Address}

theorem report_funded (hit : accepts r.id (Pure.input f))
    (paid : funded j f a r.success r.failure (output r.method (Pure.input f))) :
    report r a j f = Answer j f a r (output r.method (Pure.input f)) := by
  let p := prepared j f a
  obtain ⟨depth,room,metered⟩ := paid
  have fee : LibraryCall.fee p a = access j a := rfl
  have gas : p.env.gas = f.gas-89 := rfl
  have ok : ¬(f.gas < 89 ∨ p.env.gas < LibraryCall.fee p a) := by
    rw [gas,fee]
    unfold linkedPrice price at room
    split at room <;> omega
  rw [report,ite_eq_left hit]
  dsimp only
  rw [ite_eq_right ok]
  have enough : (LibraryABI.charge r (Pure.input f)).cost ≤ LibraryCall.grant p a := by
    change _ ≤ Calls.forwarded _ _
    rw [LibraryABI.charge]
    cases h : output r.method (Pure.input f) <;> rw [h] at metered <;> exact metered
  rw [LibraryCall.funded (p := p) (b := LibraryABI.charge r (Pure.input f)) depth enough]
  have values : output r.method (Pure.input f) = none ∨ ∃ n, output r.method (Pure.input f) = some n := by
    cases output r.method (Pure.input f) <;> simp
  rcases values with h | ⟨n,h⟩ <;> rw [h] at room <;> simp only [Answer,LibraryABI.charge,h,show prepared j f a = p from rfl]
  · simp only [linkedPrice,price,Option.isSome_none,Bool.false_eq_true,ite_false] at room
    have clear : ¬ p.env.gas - (LibraryCall.fee p a + r.failure) < 18 := by rw [gas,fee]; omega
    simp only [finish,refuse,clear,linkedPrice,price,valueExit,Option.isSome_none,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false]
    rw [fee,gas,Nat.sub_sub,Nat.sub_sub]
    congr 2 <;> omega
  · simp only [linkedPrice,price,Option.isSome_some,ite_true] at room
    have clear : ¬ p.env.gas - (LibraryCall.fee p a + r.success) < 19 := by rw [gas,fee]; omega
    simp only [finish,clear,linkedPrice,price,valueExit,Option.isSome_some,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false]
    rw [fee,gas,Nat.sub_sub,Nat.sub_sub]
    congr 2 <;> omega

/-- A link checks the selector against the public (one-method) contract,
    both deployed images, the library row and the same Nat-level result.
    Even other methods of the library are forbidden at this address. -/
structure Paired (lib : DSL.Contract) (name : String) (a : Address) (r : LibraryABI.Row)
    (library localCode externalCode : Bytes) (good bad : Nat) : Prop where
  nameEq : r.method.name = name
  nonnative : Calls.precompile a = false
  valid : (project lib r.method).valid = true
  localABI : Surface.Closed (project lib r.method) localCode
  externalABI : Surface.Closed (project lib r.method) externalCode
  decodes : ∀ i, Surface.Single (project lib r.method) i ↔ accepts r.id i
  semantics : ∀ i, accepts r.id i → ∀ (ctx : DSL.Context),
    ctx.args = Surface.args r.method.toSignature i → DSL.Ty.address.fits ctx.sender = true →
    ∀ out s,
      ((project lib r.method).admits name ctx [] out s ↔ lib.admits name ctx [] out s) ∧
      (lib.admits name ctx [] out s ↔ out = DSL.Outcome.ofValue (output r.method i) ∧ s = ctx.read)
  direct : ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = localCode → run j f =
      some (Pure.expected (quote r.id r.method good bad (Pure.input f)) j f.gas)
  linked : ∀ (j : State) (f : Frame), Calls.precompile f.codeAt = false →
    j.ledger.code f.codeAt = externalCode → j.ledger.code a = library →
    run j f = some (report r a j f)

variable {name : String} {locInit localCode remote : Bytes} {creation good bad : Nat}

theorem pair (cert : LibraryABI.Certified lib init rt base total early unknown rs)
    (mem : r ∈ rs) (key : r.method.name = name)
    (single : Binary (project lib r.method) name r.id locInit localCode creation good bad r.method)
    (native : Calls.precompile a = false) (bytes : remote = runtime r.id a) :
    Paired lib name a r rt localCode remote good bad := by
  subst remote name
  have row := cert.checked r mem
  have decode (i : EVM.Input) :
      Surface.Single (project lib r.method) i ↔ accepts r.id i := by
    rw [← show Surface.Matches r.method.toSignature i ↔ accepts r.id i from row.decodes i]
    simp only [Surface.Single,Surface.Decodes,DSL.Contract.abi,project,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun ⟨s,⟨e,h⟩,_⟩ => e ▸ h, fun h => ⟨_,⟨rfl,h⟩,fun _ e => e.1.symm⟩⟩
  refine ⟨rfl,native,single.valid,single.closedABI,?_,decode,?_,?_,?_⟩
  · intro j f ordinary loaded miss
    apply Surface.refused
    refine ⟨51,?_⟩
    have h := invalid (a := a) (sig := r.id) (single.selectorID ▸ EVM.methodID_lt _)
      (fun hit => miss ((decode _).mpr hit)) loaded
    rw [run_of_path ordinary (Path.refl _) h,refuse]
    split <;> rfl
  · intro i hit ctx args addr out s
    have libSpec := (cert.method mem ((row.decodes i).mpr hit)).2.2.1 ctx args addr out s
    unfold Surface.args at args
    rw [row.args] at args
    exact ⟨(single.spec i ctx args addr out s).trans libSpec.symm,libSpec⟩
  · intro j f ordinary loaded
    exact run_pure ordinary loaded single.call
  · intro j f ordinary loaded code
    exact execute cert mem ordinary loaded native code


/-- Compare two worlds at a common entry frame. The inline implementation has
    no subcall. The linked implementation warms its dependency on success.
    A revert restores the checkpoint and preserves the child's observation. -/
theorem Paired.agree (h : Paired lib name a r rt localCode remote good bad)
    (left right : State) (ordinary : Calls.precompile f.codeAt = false)
    (code : left.ledger.code f.codeAt = localCode)
    (host : right.ledger.code f.codeAt = remote) (installed : right.ledger.code a = rt)
    (decoded : Surface.Single (project lib r.method) (Pure.input f))
    (localGas : price good bad (output r.method (Pure.input f)) ≤ f.gas)
    (externalGas : funded right f a r.success r.failure (output r.method (Pure.input f))) :
    ∃ v : Option Nat,
      (∀ (ctx : DSL.Context), ctx.args = Surface.args r.method.toSignature (Pure.input f) →
        DSL.Ty.address.fits ctx.sender = true → ∀ out s,
        (project lib r.method).admits name ctx [] out s ↔ out = DSL.Outcome.ofValue v ∧ s = ctx.read) ∧
      run left f = some ⟨left,valueExit v,f.gas-price good bad v,[]⟩ ∧
      run right f = some (Answer right f a r v) := by
  have hit := (h.decodes _).mp decoded
  refine ⟨output r.method (Pure.input f),?_,?_,?_⟩
  · intro ctx args sender out s
    have eq := h.semantics _ hit ctx args sender out s
    exact eq.1.trans eq.2
  · rw [h.direct left f ordinary code,quote,ite_eq_left ⟨hit.1.1,hit.1.2,hit.2⟩]
    cases out : output r.method (Pure.input f) <;> rw [out] at localGas <;>
      dsimp only [Pure.expected] <;> split <;> first | rfl | (rename_i low; exact absurd low (Nat.not_lt.mpr localGas))
  · rw [h.linked right f ordinary host installed,report_funded hit externalGas]

/-- Single request binding both deployment receipts, both runtime images and
    the useful prices. Library creation and the rest of its methods are
    checked independently by LibraryABI.Certified. -/
structure Delivery (lib : DSL.Contract) (name : String) (a : Address) (library : Bytes)
    (sig good bad sharedGood sharedBad : Nat)
    (localInit localCode externalInit externalCode : Bytes)
    (localBase localTotal externalBase externalTotal : Nat) : Prop where
  checked : ∃ r : LibraryABI.Row, r.id = sig ∧ r.success = sharedGood ∧ r.failure = sharedBad ∧
    r.method ∈ lib.methods ∧
    Deployment.Price (project lib r.method) localInit localCode localBase localTotal ∧
    Deployment.Price (project lib r.method) externalInit externalCode externalBase externalTotal ∧
    Paired lib name a r library localCode externalCode good bad

end FormalEVM.Proof.LibraryClient
