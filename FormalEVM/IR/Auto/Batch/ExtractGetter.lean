import FormalEVM.IR.Auto.Batch.GetterGas

/-! Project a getter from an already certified dispatch table. The index
is local to the read group, which can be any selection of ABI entries. -/
namespace FormalEVM.IR.Auto
open EVM DSL.Fixed World.Execution Surface

/-- Look up the endpoint and its certificate in lockstep. -/
theorem FrameProof.obligations.get {σ α : Type} {P : Endpoint σ → α → Prop}
    {ds : List (Endpoint σ)} {bs : List α} {d : Endpoint σ} {b : α}
    (allRows : FrameProof.obligations P ds bs) (k : Nat)
    (method : ds[k]? = some d) (row : bs[k]? = some b) : P d b := by
  induction ds generalizing bs k with
  | nil => simp at method
  | cons d ds ih =>
    cases bs with
    | nil => simp at row
    | cons b bs =>
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at method row
        subst_vars
        exact allRows.1
      | succ k => exact ih allRows.2 k method row

namespace Batch.Timed.Calls.GetterEstimate
variable {σ : Type} {c : Bytes} {layout : List (FieldRead σ)}
  {ds : List (Endpoint σ)} {d : Endpoint σ} {b : GetterEstimate}

theorem extract (table : {bs : List GetterEstimate // FrameProof.obligations (Valid c layout) ds bs})
    (k : Nat) (method : ds[k]? = some d) (row : table.val[k]? = some b) :
    Valid c layout d b := table.property.get k method row

/-- Check the full DSL method by definitional equality, and compare the
computed price and signature using the same index in the kernel. -/
macro "verify_getter " table:term " at " k:num : tactic =>
  `(tactic| exact extract $table $k (by rfl) (by decide +kernel))

/-- A successful scalar getter, including the exact budget behavior of the
certified bytecode. An exhausted frame has an exceptional exit. -/
def Scalar (c : Bytes) (layout : List (FieldRead σ)) (tag cap : Nat) (get : σ → Nat) :=
  ∀ (j : State) (f : World.Frame) (s : σ),
    j.ledger.code f.codeAt = c → World.Calls.precompile f.codeAt = false →
    Region.sig (World.Pure.input f) = tag → Region.allowed 4 (World.Pure.input f) →
    ¬Gate.locked j f.owner → Represents layout s (project j f.owner) →
    ∃ t, t.current = (project j f.owner).current ∧ Gate.Tariff j f cap false (write 32 (get s)) t

/-- Specialize the generic DSL outcome using its certified slot and ABI
width. No extra success or range hypothesis is needed. -/
theorem scalarAgrees {name : String} {kind : Atom} {get : σ → Nat} {ctx : Context}
    {i : Input} {a : σ} {s t : Storage.State} {rev : Bool} {data : Bytes}
    (k : Nat) (binding : ∃ slot, layout[k]? = some (Surface.scalar name slot kind get))
    (rep : Represents layout a s)
    (h : Agrees (scalarQuery name kind get) a ctx i s rev data t) :
    rev = false ∧ data = write 32 (get a) ∧ t.current = s.current := by
  obtain ⟨slot, row⟩ := binding
  have exactRead := Surface.agrees (i := i) (ctx := ctx)
    (List.mem_of_getElem? row) rep
  change Agrees (scalarQuery name kind get) _ _ _ _ false _ _ at exactRead
  rcases exactRead with ⟨bad,_⟩ | ⟨v,_,_,encoded,_,accepted⟩
  · contradiction
  rcases h with ⟨_,_,_,bad⟩ | ⟨x,cell,rfl,rfl,rfl,returned⟩
  · rw [accepted] at bad
    contradiction
  rw [accepted] at returned
  have same : v = x := by simpa using returned
  have stored : s.current slot = get a :=
    (rep _ (List.mem_of_getElem? row) 0 (show 0 < 1 by decide)).1
  change write 32 (s.current slot) = write 32 v at encoded
  exact ⟨rfl,(congrArg (write 32) same.symm).trans
    (encoded.symm.trans (congrArg (write 32) stored)),rfl⟩

/-- The slot and return type come from the already checked layout.
The index need not coincide with the position in the dispatch group. -/
theorem Valid.scalar {name : String} {kind : Atom} {get : σ → Nat} {tag : Nat}
    (valid : Valid c layout (scalarQuery name kind get) b)
    (k : Nat) (binding : ∃ slot, layout[k]? = some (Surface.scalar name slot kind get))
    (selector : FixedEntry.tag (scalarQuery name kind get).header = tag) :
    Scalar c layout tag b.frame get := by
  intro j f a img native hit allow free rep
  obtain ⟨rev,data,t,h,price⟩ := valid.2 j f a img native (hit.trans selector.symm) allow free rep
  obtain ⟨rfl,rfl,same⟩ := scalarAgrees k binding rep h
  exact ⟨t,same,price⟩

private def uniqueIndex? (names : List String) (sig : String) : Option Nat :=
  match names.zipIdx.filterMap (fun (n,i) => if n == sig then some i else none) with
  | [i] => some i
  | _ => none

/-- ABI overloads differ by inputs. A second method with the same inputs
is ambiguous even if its return type or implementation differs. -/
def methodIndex? (ds : List (Endpoint σ)) (d : Endpoint σ) :=
  uniqueIndex? (ds.map fun e => e.header.canonical) d.header.canonical

/-- Look up a scalar independently of the order of the read group.
The returned index locates the binding, not the physical storage slot. -/
def layoutIndex? (layout : List (FieldRead σ)) (name : String) :=
  uniqueIndex? (layout.map fun r => r.endpoint.header.canonical) (DSL.Fixed.signature name [])

theorem named (table : {bs : List GetterEstimate // FrameProof.obligations (Valid c layout) ds bs})
    (found : (methodIndex? ds d).isSome)
    (method : ds[(methodIndex? ds d).get found]? = some d)
    (row : table.val[(methodIndex? ds d).get found]? = some b) :
    Valid c layout d b := extract table _ method row

theorem Valid.namedScalar {name : String} {kind : Atom} {get : σ → Nat} {tag : Nat}
    (valid : Valid c layout (scalarQuery name kind get) b)
    (found : (layoutIndex? layout name).isSome)
    (binding : ∃ slot, layout[(layoutIndex? layout name).get found]? = some (Surface.scalar name slot kind get))
    (selector : FixedEntry.tag (scalarQuery name kind get).header = tag) :
    Scalar c layout tag b.frame get := valid.scalar _ binding selector

/-- Bind the width guarantee to the same field and signature as the getter. -/
theorem Valid.addressWidth {name : String} {get : σ → Nat}
    (_valid : Valid c layout (scalarQuery name .address get) b)
    (found : (layoutIndex? layout name).isSome)
    (binding : ∃ slot, layout[(layoutIndex? layout name).get found]? = some (Surface.scalar name slot .address get)) :
    ∀ s st, Represents layout s st → get s < 2^160 := by
  intro s st rep
  obtain ⟨_,h⟩ := binding
  exact of_decide_eq_true (rep _ (List.mem_of_getElem? h) 0 (show 0 < 1 by decide)).2

macro "verify_address_width " valid:term : tactic =>
  `(tactic| exact Valid.addressWidth $valid (by decide +kernel) (by exact ⟨_,rfl⟩))

/-- Find a unique ABI signature and check the full DSL method and its
estimate against the same row of the certified table. -/
macro "verify_getter " table:term : tactic =>
  `(tactic| exact named $table (by decide +kernel) (by rfl) (by decide +kernel))

/-- Infer the physical slot by unifying the matched layout entry. The
projection, ABI result type and expected selector must all match. -/
macro "verify_scalar_getter " valid:term : tactic =>
  `(tactic| exact Valid.namedScalar $valid (by decide +kernel) (by exact ⟨_,rfl⟩) (by decide +kernel))

end Batch.Timed.Calls.GetterEstimate
end FormalEVM.IR.Auto
