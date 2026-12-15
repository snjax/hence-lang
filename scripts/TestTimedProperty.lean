import FormalEVM.IR.Auto.Batch.Property

/-! Run with `lake env lean --trust=0 scripts/TestTimedProperty.lean`.
No test supplies a proof for an individual endpoint. -/
namespace TestTimedProperty
open FormalEVM EVM World.Execution IR IR.Auto IR.Auto.Batch Coverage DSL.Fixed

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {ready : σ → Storage.State → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {measure : σ → Nat} {ord : DSL.Property.Order}

section Generator
variable (certified : Timed.Certified init rt plan ctor encode inv router events ds groups ready)
    (total : Timed.Total init rt plan ctor encode inv router ds groups ready)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (initial : ∀ s, inv s → P s)

-- These applications are the generated certificate's entire proof.
example : Timed.ExactProperty init rt plan ctor encode inv router ds groups ready P measure ord :=
  certified.property total methods initial

example : Timed.Property init rt plan ctor encode inv router ds groups ready P measure ord :=
  total.property methods initial

-- Reusing the source proof for another order, field, constructor, runtime
-- or API must fail. A conditional result cannot lose its precondition.
include certified total methods initial in
example (_otherMeasure : σ → Nat) (_otherOrder : DSL.Property.Order)
    (_otherCtor : Constructor σ) (_otherCode : Bytes) (_extra : Endpoint σ) : True := by
  fail_if_success
    have : Timed.ExactProperty init rt plan ctor encode inv router ds groups ready P measure _otherOrder :=
      certified.property total methods initial
  fail_if_success
    have : Timed.ExactProperty init rt plan ctor encode inv router ds groups ready P _otherMeasure ord :=
      certified.property total methods initial
  fail_if_success
    have : Timed.ExactProperty init rt plan _otherCtor encode inv router ds groups ready P measure ord :=
      certified.property total methods initial
  fail_if_success
    have : Timed.ExactProperty init _otherCode plan ctor encode inv router ds groups ready P measure ord :=
      certified.property total methods initial
  fail_if_success
    have : Timed.ExactProperty init rt plan ctor encode inv router (_extra :: ds) groups ready P measure ord :=
      certified.property total methods initial
  fail_if_success
    have : Timed.ExactProperty init rt plan ctor encode inv router ds groups ready P measure ord :=
      certified.property total methods (fun _ h => h)
  trivial
end Generator

-- Eliminate the constructor and actual series, then inspect the first
-- receipt even if it rolls back. The rest may cross transaction boundaries.
example {r : Creation.Request} {data code : Bytes} {s : Storage.State} {fee : Nat}
    (deployed : Creation.run (init ++ data) r = .created code s fee)
    (native : World.Calls.precompile r.addr = false)
    (peers : World.Calls.Ledger Accounts) (op : Opening) (i : Invocation) (rest : List Invocation)
    (direct : ∀ k ∈ i :: rest, Direct r.addr k.frame)
    (certificate : Timed.ExactProperty init rt plan ctor encode inv router ds groups ready P measure ord) :
    let j := Creation.activate r.addr code s peers op
    ∃ o outs last a b, series (i :: rest) j = some (o :: outs,last) ∧
      Timed.invoke ctor r (Batch.decode plan.types.length data) = .done a ∧
      StrictStep router ds groups encode (i.enter j) a i.frame o b ∧
      Timed.Exact (encode a) (project (i.enter j) r.addr) ∧
      Timed.Exact (encode b) (project o.pending r.addr) ∧
      P a ∧ P b ∧ ord.holds (measure a) (measure b) := by
  obtain ⟨outs,last,ran,_,_,_,a,_,src,_,_,path,_⟩ :=
    certificate peers op (i :: rest) deployed native direct
  cases path with
  | cons pre entry _ step tail =>
    refine ⟨_,_,_,a,_,ran,src,step.1,entry.1.2.2,?_,entry.2,?_,step.2⟩
    all_goals
      cases tail with
      | nil post | cons post => first | exact post.1.2.2 | exact post.2

-- No semantic membership proof is needed for malformed input or low gas.
example {a : σ} {j : State} {o : Outcome} {f : World.Frame}
    (bad : o.exit.success = false) (undo : o.pending = j)
    (methods : DSL.Fixed.Property.Claim P ds measure ord) (pre : P a) :
    P a ∧ ord.holds (measure a) (measure a) :=
  (Step.abort (ds := ds) (encode := encode) (a := a) (f := f) bad undo).measured methods pre

#print axioms FormalEVM.IR.Auto.Batch.Timed.Certified.property
end TestTimedProperty
