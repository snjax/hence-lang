import Hence.Core.Sound.Package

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
  | none => .invalid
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

/-- No argument is a string, and every word of the storage is a whole value. -/
def Package.numbers (P : Package) : Bool :=
  P.spec.methods.all (·.inputs.all Abi.Slot.static) && P.spec.creation.inputs.all Abi.Slot.static &&
    P.places.all (·.2.part == .whole)

theorem Package.unchanged {P : Package} (h : P.numbers = true) :
    Abi.input P.spec = Before.input P.spec ∧ P.cells = Before.cells P ∧
    P.creationPrice = Before.creationPrice P ∧ ∀ m ∈ P.spec.methods, Package.callPrice m = Before.callPrice m := by
  unfold numbers at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨methods,creation⟩,places⟩ := h
  have methods := List.all_eq_true.mp methods
  refine ⟨funext fun data => Abi.input_static methods,funext fun s => funext fun c => ?_,funext fun init => ?_,fun m mem => ?_⟩
  · unfold cells Before.cells
    cases e : P.places.find? (fun p => p.2.entry = c.entry ∧ p.2.field = c.field) with
    | none => rfl
    | some x =>
      have whole := List.all_eq_true.mp places _ (List.mem_of_find?_eq_some e)
      dsimp only
      rw [beq_iff_eq.mp whole]; rfl
  · unfold creationPrice Before.creationPrice
    rw [Abi.size_static creation]
  · unfold callPrice Before.callPrice
    rw [Abi.size_static (methods m mem)]

end Hence.Core
