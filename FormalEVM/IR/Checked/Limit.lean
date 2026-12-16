import FormalEVM.IR.Checked.Loop

/-! Input-independent bounds for the same instruction lists and bounded
iterations used in checked bytecode paths. Early rejection can only
shorten the paid prefix. -/
namespace FormalEVM.IR.Checked

theorem optionalGas_le {α} {x : Option α} {f : α → Nat} {cap : Nat}
    (h : ∀ a, f a ≤ cap) : (x.map f).getD 0 ≤ cap := by
  cases x with
  | none => exact Nat.zero_le _
  | some a => exact h a

theorem branchGas_le {p : Prop} [Decidable p] {a b x y : Nat}
    (l : a ≤ x) (r : b ≤ y) : (if p then a else b) ≤ max x y := by
  split
  · exact Nat.le_trans l (Nat.le_max_left ..)
  · exact Nat.le_trans r (Nat.le_max_right ..)

def Ops.limit (reject : Nat) (ops : List Op) : Nat :=
  (ops.map (Op.fee reject)).sum

theorem Ops.gas_le (reject : Nat) (ops : List Op) (xs : List Nat) :
    Ops.gas reject ops xs ≤ Ops.limit reject ops := by
  induction ops generalizing xs with
  | nil => exact Nat.le_refl 0
  | cons op ops ih =>
    rw [gas,limit,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.le_refl _) (optionalGas_le ih)

def finishLimit (reject : Nat) (ops : List Op) := Ops.limit reject ops + 11

theorem finishGas_le (reject : Nat) (ops : List Op) (xs : List Nat) (out : Option Nat) :
    finishGas reject ops xs out ≤ finishLimit reject ops := by
  unfold finishGas finishLimit
  exact Nat.add_le_add (Ops.gas_le ..) (by split <;> decide)

def Loop.limit (reject entry eps : Nat) (plan : List Step) (n k : Nat) : Nat :=
  (1 + Ops.limit reject (plan.map Step.op) + Within.advanceFee entry eps) * k +
    finishLimit reject ((cleanup n).map Step.op)

theorem Loop.gas_le (reject entry eps : Nat) (e : DSL.Checked.Expr) (plan : List Step)
    (xs : List Nat) (k v : Nat) :
    gas reject entry eps e plan xs k v ≤ limit reject entry eps plan xs.length k := by
  induction k generalizing v with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [gas,limit,Nat.mul_succ]
    have work := Ops.gas_le reject (plan.map Step.op) (v::(k+1)::xs)
    refine Nat.le_trans (Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add work
      (optionalGas_le (cap := Within.advanceFee entry eps +
        limit reject entry eps plan xs.length k) ?_))) ?_
    · intro w
      apply Nat.add_le_add (Nat.le_refl _)
      split
      · unfold cleanGas
        exact Nat.le_trans (finishGas_le ..) (Nat.le_add_left _ _)
      · exact ih w
    · unfold limit
      omega

end FormalEVM.IR.Checked

namespace FormalEVM.IR.Checked

/-- Infer a single price *before* introducing the variable inputs. Lean
rejects any inferred bound that leaks an input into this outer scope. -/
def inferLimit {P : Nat → Prop} {n : Nat} (proof : P n) : {x : Nat // P x} := ⟨n,proof⟩

/-- Synthesize the price and its certificate together. `leaf` is an optional
rule for a previously priced function. Only additive costs, early returns,
branches, and the checked operation and loop primitives are structural. -/
macro "bound_gas" leaf:term : tactic =>
  `(tactic| repeat' first
    | exact ($leaf:term)
    | exact Ops.gas_le ..
    | exact finishGas_le ..
    | exact Loop.gas_le ..
    | (apply optionalGas_le; intro _)
    | apply branchGas_le
    | apply Nat.add_le_add
    | exact Nat.le_refl _)

end FormalEVM.IR.Checked
