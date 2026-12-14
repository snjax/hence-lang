import FormalEVM.IR.Checked.Update.Refinement
import FormalEVM.IR.Auto.FrameLink

/-! Match source fields to an independently declared consecutive storage
    record by name. This works for any selected subset in any order. -/
namespace FormalEVM.IR.Checked.Update.Record
open DSL.Checked (Update)
open Auto.FrameProof (Fits overlay)
open World.Execution

variable {σ : Type} {names : List String} {encode : σ → List Nat}
  {p : Plan} {d : Update} {raw : List Nat}

def select (names : List String) (encode : σ → List Nat) (d : Update) (a : σ) :=
  d.fields.map fun name => (encode a)[names.idxOf name]?.getD 0

def matchesPlan (names : List String) (p : Plan) (d : Update) :=
  names.Nodup ∧ (∀ name ∈ d.fields, name ∈ names) ∧ p.keys = d.fields.map names.idxOf

instance : Decidable (matchesPlan names p d) := by unfold matchesPlan; infer_instance

theorem snapshot (size : ∀ a, (encode a).length = names.length)
    (ok : matchesPlan names p d) (a : σ) (s : EVM.Storage.State) (rep : Fits encode a s) :
    p.keys.map s.current = select names encode d a := by
  rw [ok.2.2, List.map_map, show s.current = _ from rep]
  apply List.map_congr_left
  intro name mem
  have lt : names.idxOf name < (encode a).length :=
    size a ▸ List.idxOf_lt_length_of_mem (ok.2.1 name mem)
  simp [overlay, List.getElem?_eq_getElem lt]

def check (names : List String) (raw : List Nat) (p : Plan) :=
  match DSL.Source.CheckedUpdate.parse raw with
  | .error _ => false
  | .ok d => decide (matchesPlan names p d ∧ d.viewOnly = true ∧ writes d p = [])

def Bound (names : List String) (encode : σ → List Nat) (raw : List Nat) (p : Plan) : Prop :=
  ∃ d, (DSL.Source.CheckedUpdate.parse raw).toOption = some d ∧
    matchesPlan names p d ∧ d.viewOnly = true ∧ writes d p = [] ∧
    (∀ a s, Fits encode a s → p.keys.map s.current = select names encode d a) ∧
    ∀ a j (f : World.Frame) out vs v, Fits encode a (project j f.owner) →
      Applied p d j f out vs v →
      d.eval (select names encode d a) j.ledger.state.timestamp.val
        (Entry.args d.names.length (World.Pure.input f)) = some [v] ∧
      out.pending.ledger.state.current f.owner = j.ledger.state.current f.owner

theorem bind (size : ∀ a, (encode a).length = names.length) (ok : check names raw p = true) :
    Bound names encode raw p := by
  unfold check at ok
  cases parsed : DSL.Source.CheckedUpdate.parse raw with
  | error _ => simp [parsed] at ok
  | ok d =>
    simp only [parsed,decide_eq_true_eq] at ok
    obtain ⟨layout,view,empty⟩ := ok
    refine ⟨d,by rw [parsed];rfl,layout,view,empty,snapshot size layout,?_⟩
    intro a j f out vs v rep h
    have eq := snapshot size layout _ _ rep
    have vs_nil : vs = [] := List.eq_nil_of_length_eq_zero (by rw [h.size,empty];rfl)
    rw [← eq]
    exact ⟨by simpa only [project,vs_nil,List.nil_append] using h.values,
      by rw [h.slots,empty];rfl⟩

end FormalEVM.IR.Checked.Update.Record
