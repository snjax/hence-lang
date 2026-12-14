import FormalEVM.DSL.Ledger.Expression

/- Prove comparisons by matching repeated symbolic operands. Each occurrence
   accounts for its multiplicity. Different operands need never denote
   distinct values. An arbitrary nonlinear term may be used as an atom. -/
namespace FormalEVM.DSL.Ledger.Alias

abbrev Sum := List (Nat × Term)

def expand (k : Nat) : Term → Sum
  | .combine .add a b => expand k a ++ expand k b
  | .combine .mul (.lit n) a => expand (k*n) a
  | .combine .mul a (.lit n) => expand (k*n) a
  | a => [(k,a)]

def take (a : Term) (k : Nat) : Sum → Option Sum
  | [] => if k = 0 then some [] else none
  | (n,b)::xs =>
    if a = b then
      if k ≤ n then some ((n-k,b)::xs) else take a (k-n) xs
    else ((n,b) :: ·) <$> take a k xs

def subtract (xs : Sum) : Sum → Option Sum
  | [] => some xs
  | (n,b)::ys => do subtract (← take b n xs) ys

private def covers (a b : Term) := (subtract (expand 1 a) (expand 1 b)).isSome

variable (s : State) (x y : Nat)

private def eval : Sum → Nat
  | [] => 0
  | (k,t)::xs => k * t.value s x y + eval xs

private theorem append (xs ys : Sum) :
    eval s x y (xs ++ ys) = eval s x y xs + eval s x y ys := by
  induction xs with
  | nil => simp [eval]
  | cons h xs ih => cases h; simp [eval,ih,Nat.add_assoc]

private theorem correct (a : Term) (k : Nat) :
    eval s x y (expand k a) = k * a.value s x y := by
  induction k, a using expand.induct with
  | case1 k a b ha hb =>
    simp [expand,append,ha,hb,Term.value,Calc.apply,Nat.mul_add]
  | case2 k n a h =>
    simp [expand,h,Term.value,Calc.apply,Nat.mul_assoc]
  | case3 k a n _ h =>
    rw [expand,h] <;> try assumption
    simp [Term.value,Calc.apply,Nat.mul_assoc,Nat.mul_comm]
  | case4 k a =>
    rw [expand] <;> try assumption
    simp [eval]

private theorem take_spec (a : Term) (xs : Sum) (k : Nat) {rs : Sum}
    (ok : take a k xs = some rs) :
    eval s x y xs = k * a.value s x y + eval s x y rs := by
  induction xs generalizing k rs with
  | nil => simp [take] at ok; obtain ⟨rfl,rfl⟩ := ok; simp
  | cons h xs ih =>
    obtain ⟨n,b⟩ := h
    rw [take] at ok
    split at ok
    · subst b
      split at ok
      · cases ok
        simp only [eval]
        rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by assumption)]
      · have smaller := ih _ ok
        rw [eval, smaller, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    · obtain ⟨rest,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp only [eval,ih _ h]
      omega

private theorem subtract_spec (ys xs : Sum) {rs : Sum} (ok : subtract xs ys = some rs) :
    eval s x y xs = eval s x y ys + eval s x y rs := by
  induction ys generalizing xs with
  | nil => cases ok; simp [eval]
  | cons h ys ih =>
    obtain ⟨n,b⟩ := h
    rw [subtract] at ok
    obtain ⟨rest,h,next⟩ := Option.bind_eq_some_iff.mp ok
    rw [take_spec s x y b xs n h, ih rest next, eval, Nat.add_assoc]

private theorem covered {a b : Term} (yes : covers a b = true) :
    b.value s x y ≤ a.value s x y := by
  obtain ⟨rest,r⟩ := Option.isSome_iff_exists.mp yes
  have cost := subtract_spec s x y _ _ r
  simp only [correct,Nat.one_mul] at cost
  omega

/-- Relax the debit through natural-number division and subtraction.
    The exact test runs first so matching repeated nonlinear terms still works. -/
def upper : Term → Term
  | .combine .div a _ | .combine .sub a _ => upper a
  | .combine .add a b => .combine .add (upper a) (upper b)
  | .combine .mul a b => .combine .mul (upper a) (upper b)
  | t => t

def dominates (a b : Term) := covers a b || covers a (upper b)

private theorem upper_le (t : Term) : t.value s x y ≤ (upper t).value s x y := by
  induction t with
  | combine op a b ih jh =>
    cases op with
    | add => exact Nat.add_le_add ih jh
    | mul => exact Nat.mul_le_mul ih jh
    | sub => exact Nat.le_trans (Nat.sub_le _ _) ih
    | div => exact Nat.le_trans (Nat.div_le_self _ _) ih
  | _ => exact Nat.le_refl _

theorem sound {a b : Term} (yes : dominates a b = true) :
    b.value s x y ≤ a.value s x y := by
  rcases Bool.or_eq_true_iff.mp yes with h | h
  · exact covered s x y h
  · exact Nat.le_trans (upper_le s x y b) (covered s x y h)

end FormalEVM.DSL.Ledger.Alias
