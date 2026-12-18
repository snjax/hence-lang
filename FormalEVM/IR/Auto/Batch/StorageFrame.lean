import FormalEVM.IR.Auto.Batch.Isolation

/-! A frame condition on the actual persistent words owned by the called
contract. Each changed key must have *both* its entry and exit word in
the source layout, for one and the same successful DSL transition. Thus
allocated but untouched fields, padding and arbitrary unallocated keys
are protected as well. No assumption that unused storage is zero. -/
namespace FormalEVM.IR.Auto.Batch
open EVM World.Execution DSL.Fixed FrameProof Coverage

variable {σ : Type} {slots : σ → List Nat} {ds : List (Endpoint σ)}
  {a b : σ} {s t : Storage.State} {j : State} {f : World.Frame} {o : Outcome}

namespace StorageFrame

/-- A representation may justify a difference only with the two exact words. -/
abbrev Layout (σ : Type) := σ → σ → Nat → Nat → Nat → Prop

def field (slots : σ → List Nat) : Layout σ := fun a b k x y =>
  (slots a)[k]? = some x ∧ (slots b)[k]? = some y

def Preserved (layout : Layout σ) (a b : σ) (s t : Storage.State) : Prop :=
  ∀ k, s.current k ≠ t.current k → layout a b k (s.current k) (t.current k)

/-- Take the identity to protect a whole word, or project a mask or subfield.
This also works on a word containing a different field that did change. -/
theorem Preserved.read {layout : Layout σ} (h : Preserved layout a b s t)
    {α : Type} (k : Nat) (get : Nat → α)
    (untouched : ∀ x y, layout a b k x y → get x = get y) :
    get (s.current k) = get (t.current k) := by
  by_cases same : s.current k = t.current k
  · rw [same]
  exact untouched _ _ (h k same)

/-- The selector, arguments, return bytes and storage share one source replay.
An exception or revert restores the entire entry journal. -/
def Matches (layout : Layout σ) (ds : List (Endpoint σ))
    (j : State) (a : σ) (f : World.Frame) (o : Outcome) : Prop :=
  (o.exit.success = false ∧ o.pending = j) ∨
  ∃ d ∈ ds, Hit f d ∧ Allows f d ∧ ¬ Gate.locked j f.owner ∧
    ∃ tr res, (Remote.program d a j f).replay tr = some (.success res) ∧
      o.exit = .returned (FrameProof.payload res.values) ∧
      o.pending.ledger.state.transient f.owner 0 = 0 ∧
      Preserved layout a res.state (project j f.owner) (project o.pending f.owner)

/-- Reduce a physical frame proof to a sparse update of the fallback table.
An encoded prefix and an additional table need not exhaust storage. -/
theorem overlayFrame {base : Nat → Nat} {layout : Layout σ}
    (width : (slots a).length = (slots b).length) (pre : Fits slots a s)
    (post : t.current = overlay (slots b) base)
    (fields : ∀ k x y, field slots a b k x y → layout a b k x y)
    (extra : ∀ k, s.current k ≠ base k → layout a b k (s.current k) (base k)) :
    Preserved layout a b s t := by
  intro k changed
  by_cases inside : k < (slots b).length
  · have old : k < (slots a).length := width.symm ▸ inside
    apply fields
    constructor
    · have read := congrFun pre k
      simp only [overlay,List.getElem?_eq_getElem old,Option.getD_some] at read
      rw [read,List.getElem?_eq_getElem old]
    · rw [post,overlay,List.getElem?_eq_getElem inside]; rfl
  · have outside : t.current k = base k := by
      rw [post,overlay,List.getElem?_eq_none (Nat.le_of_not_gt inside)]; rfl
    rw [outside] at changed ⊢
    exact extra _ changed

theorem applied (width : (slots a).length = (slots b).length)
    (pre : Fits slots a s) (post : Applied slots s b t) : Preserved (field slots) a b s t :=
  overlayFrame width pre post (fun _ _ _ h => h) (fun _ h => (h rfl).elim)

theorem step (width : ∀ x y, (slots x).length = (slots y).length)
    (pre : Fits slots a (project j f.owner)) (h : Step ds slots j a f o b) :
    Matches (field slots) ds j a f o := by
  cases h with
  | abort fail back => exact .inl ⟨fail,back⟩
  | commit mem hit free allow tr res path out change release =>
    exact .inr ⟨_,mem,hit,allow,free,tr,res,path,out,release,applied (width _ _) pre change⟩

end StorageFrame

namespace Timed

def Framed (code : Bytes) (slots : σ → List Nat) (ready : σ → Storage.State → Prop)
    (ds : List (Endpoint σ)) : Prop :=
  ∀ {j : State} {a : σ} {f : World.Frame} {o : Outcome},
    j.ledger.code f.codeAt = code → f.codeAt = f.owner →
    ready a (project j f.owner) → World.Execution.run j f = some o →
    Isolated (ds.map Endpoint.header) j f o ∧
    StorageFrame.Matches (StorageFrame.field slots) ds j a f o

theorem Certified.frame {boot code : Bytes} {plan : Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {p : Bucket.Plan} {events : List Event} {gs : List (Group σ)}
    {ready : σ → Storage.State → Prop}
    (v : Certified boot code plan ctor slots safe p events ds gs ready) :
    Framed code slots ready ds := by
  intro j a f o image direct pre actual
  have fits := v.closed.fits pre
  obtain ⟨_,h⟩ := v.runtime.strictStep v.supplied image direct pre fits actual
  exact ⟨isolated h.reentry, StorageFrame.step v.width fits h.step⟩

end Timed
end FormalEVM.IR.Auto.Batch
