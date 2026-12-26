import Hence.Core.Sound.Package
import Hence.Core.Exec.Parts

/-! Strings among the arguments and in the storage changed four definitions in the statement of a certificate.
`Before` has them as they were. For a package without such strings `Package.unchanged` proves that they mean the same,
so its certificate says what it said before. -/
namespace Hence.Core
open EVM Spec

namespace Before

/-- `Abi.input`, what calldata means. -/
def input (p : Core.Spec) (data : Bytes) : Spec.Input :=
  if data = [] then .plain else
  match Abi.target p data with
  | none => if p.receiver.isSome then .plain else .invalid
  | some m =>
    if data.length < 4+32*Abi.words m.inputs then .invalid
    else .method m.canonical (Abi.values (flat m.inputs) (Abi.head data (Abi.words m.inputs)))

/-- `Package.cells`, the word that a logical state prescribes for a storage cell. -/
def cells (P : Package) (s : Spec.State) (c : Storage.Cell) : Nat :=
  match P.places.find? (fun p => p.2.entry = c.entry ∧ p.2.field = c.field) with
  | some (t,_) => s t c.keys
  | none => 0

def creationPrice (P : Package) (init : Bytes) : Nat :=
  let n := init.length + 32 * Abi.words P.spec.creation.inputs
  21000 + 32000 + 2 * EVM.words n + 16 * n

def callPrice (m : Spec.Method) : Nat := 21000 + 16 * (4 + 32 * Abi.words m.inputs)

end Before

/-- No argument is a string, every call is properly encoded, and every word of the storage is one whole value. -/
def Package.numbers (P : Package) : Bool :=
  P.spec.methods.all (·.inputs.all Abi.Slot.static) && P.spec.creation.inputs.all Abi.Slot.static &&
    (P.places.all (fun x => x.2.part == .whole && x.2.shift == 0) &&
      decide (P.places.map fun p => (p.2.entry,p.2.field)).Nodup) && P.spec.decoding == {}

theorem Package.unchanged {P : Package} (h : P.numbers = true) :
    Abi.input P.spec = Before.input P.spec ∧ P.cells = Before.cells P ∧
    P.creationPrice = Before.creationPrice P ∧ ∀ m ∈ P.spec.methods, Package.callPrice m = Before.callPrice m := by
  unfold numbers at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨methods,creation⟩,places⟩,strict⟩ := h
  have methods := List.all_eq_true.mp methods
  rw [Bool.and_eq_true,decide_eq_true_eq] at places
  obtain ⟨places,own⟩ := places
  refine ⟨funext fun data => Abi.input_static strict methods,funext fun s => funext fun c => ?_,funext fun init => ?_,fun m mem => ?_⟩
  · unfold Before.cells
    cases e : P.places.find? (fun p => p.2.entry = c.entry ∧ p.2.field = c.field) with
    | none =>
      refine (hold_spread (P := P) s ▸ P.hold_none (List.eq_nil_iff_forall_not_mem.mpr fun x m => ?_))
      exact List.find?_eq_none.mp e x (Package.among_iff.mp m).1 (by simpa using (Package.among_iff.mp m).2)
    | some x =>
      have mem := List.mem_of_find?_eq_some e
      have here := by simpa using List.find?_some e
      have this := List.all_eq_true.mp places _ mem
      rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at this
      have one : P.among c.entry c.field = [x] := P.among_one own mem here
      rw [← hold_spread,P.hold_alone one this.2]
      dsimp only
      unfold Exec.spread
      rw [this.1]; rfl
  · unfold creationPrice Before.creationPrice
    rw [Abi.size_static creation]
  · unfold callPrice Before.callPrice
    rw [Abi.size_static (methods m mem)]

end Hence.Core
