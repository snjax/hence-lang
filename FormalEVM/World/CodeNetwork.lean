import FormalEVM.World.CodeProgress

/-! Progress for a network of runtime images. The address graph can be
    cyclic. Gas decreases on entry to a child, including a call to self. -/
namespace FormalEVM.World.Execution.Coverage
open Calls

/-- The root and each frame reached by a finite execution prefix. The
    prefix can contain earlier returns. Entry itself requires no receipt
    for the new child or its active ancestors. -/
inductive Descendant (j : State) (f : Frame) : State → Frame → Prop
  | root : Descendant j f j f
  | enter {k g p t} : Descendant j f k g → Reached (start k g) p →
      step p = .enter t → Descendant j f t.entry t.child

variable {j k : State} {f g : Frame} {root p : Process}

/-- The account owning the storage can differ from the code address on
    DELEGATECALL. Check the bytes at the actual code address in every case. -/
def Network (j : State) (f : Frame) : Prop :=
  ∀ ⦃k g⦄, Descendant j f k g →
    accepts (k.ledger.code g.codeAt) = true ∧ precompile g.codeAt = false

theorem Descendant.images (node : Descendant j f k g) : k.ledger.code = j.ledger.code := by
  induction node with
  | root => rfl
  | enter _ reached move ih =>
    exact ((child_code move).trans reached.images).trans ih

/-- Check all entries once. Membership below binds each address to the
    corresponding bytes in the initial code map, even under delegation. -/
def catalog (table : List (Address × Bytes)) : Bool :=
  table.all fun (addr, code) => accepts code && !precompile addr

theorem Network.of_catalog {table : List (Address × Bytes)} (cert : catalog table = true)
    (bound : ∀ ⦃k g⦄, Descendant j f k g → (g.codeAt, j.ledger.code g.codeAt) ∈ table) :
    Network j f := by
  intro k g node
  rw [node.images]
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using List.all_eq_true.mp cert _ (bound node)

theorem Reached.gas (h : Reached root p) : p.env.gas ≤ root.env.gas := by
  induction h with
  | start => exact Nat.le_refl _
  | next _ move ih => exact Nat.le_trans (Nat.le_of_lt (next_lt move)) ih
  | @returned _ _ a _ move ran ih =>
    exact Nat.le_trans (Nat.le_of_lt (decrease (a:=a) (entered_step move) (metered ran))) ih

/-- Every reached frame has a modeled outcome, including exceptional exits
    and reverts. Only coverage is required of the code reached by a call. -/
theorem Network.receipt (covered : Network j f) (node : Descendant j f k g) :
    ∃ a, run k g = some a := by
  induction bound : g.gas using Nat.strongRecOn generalizing k g with
  | ind n ih =>
    obtain ⟨cert, native⟩ := covered node
    refine run_total cert rfl native ?_
    intro p t reached move
    have less : t.child.gas < g.gas :=
      Nat.lt_of_lt_of_le (child_gas (entered_step move)) reached.gas
    rw [bound] at less
    exact ih _ less (node.enter reached move) rfl

theorem network_total (covered : Network j f) : ∃ a, run j f = some a :=
  covered.receipt .root

theorem network_children (covered : Network j f) : Children j f :=
  fun _ _ reached move => covered.receipt (.enter .root reached move)

end FormalEVM.World.Execution.Coverage
