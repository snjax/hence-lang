import FormalEVM.World.CodeNetwork

/-! Runtime coverage by image. A dynamic call can select any account with
    a checked image, including an account with no code. Only descendants
    of this invocation matter. Calls to native contracts remain excluded. -/
namespace FormalEVM.World.Execution.Coverage

def Ordinary (j : State) (f : Frame) :=
  ∀ ⦃k g⦄, Descendant j f k g → Calls.precompile g.codeAt = false

def Listed (table : List Bytes) (code : Bytes) := code = [] ∨ code ∈ table

def UsesImages (table : List Bytes) (j : State) (f : Frame) :=
  ∀ ⦃k g⦄, Descendant j f k g → Listed table (j.ledger.code g.codeAt)

variable {table : List Bytes} {j : State} {f : Frame}

theorem Network.of_images (checked : table.all accepts = true)
    (live : UsesImages table j f) (ordinary : Ordinary j f) : Network j f := by
  intro k g node
  refine ⟨?_,ordinary node⟩
  rw [node.images]
  rcases live node with empty | member
  · rw [empty]; rfl
  · exact List.all_eq_true.mp checked _ member

/-- Check each runtime once. The address of a call may depend on storage,
    calldata or a previous return. Empty code needs no explicit entry. -/
theorem Network.of_map (checked : table.all accepts = true)
    (known : ∀ a, Listed table (j.ledger.code a)) (ordinary : Ordinary j f) : Network j f :=
  .of_images checked (fun _ _ _ => known _) ordinary

end FormalEVM.World.Execution.Coverage
