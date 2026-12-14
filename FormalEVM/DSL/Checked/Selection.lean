import FormalEVM.DSL.Checked

/-! Strict source operations, with their arithmetic encodings checked here.
    All three alternatives are ordinary expressions. The caller must be
    able to evaluate each one. An index outside 0..2 always fails. -/
namespace FormalEVM.DSL.Checked.Expr

/-- Keep the bounds check even when two alternatives coincide.
    Suppressing zero masks reduces both code size and simultaneous stack use. -/
def pick (i a b c : Expr) : Expr :=
  let weight (e : Expr) (n : Nat) : Expr := .bin .mul e (.test .eq i (.lit n))
  let selected :=
    if a = .lit 0 ∧ b = .lit 0 then weight c 2
    else if a = .lit 0 ∧ c = .lit 0 then weight b 1
    else if b = .lit 0 ∧ c = .lit 0 then weight a 0
    else if a = b then .bin .add (.bin .mul a (.test .lt i (.lit 2))) (weight c 2)
    else if b = c then .bin .add (weight a 0) (.bin .mul b (.test .lt (.lit 0) i))
    else .bin .add (.bin .add (weight a 0) (weight b 1)) (weight c 2)
  .bin .div selected (.test .lt i (.lit 3))

def distinct (x y z : Expr) : Expr :=
  .bin .div z (.bin .sub (.lit 1) (.test .eq x y))

variable {args : List Nat} {a b c i : Expr} {x y z k : Nat}

theorem distinct_eval (ax : a.eval args = some x) (by' : b.eval args = some y) :
    (distinct a b c).eval args = if x ≠ y then c.eval args else none := by
  cases hz : c.eval args <;> by_cases h : x = y <;>
    simp [distinct,eval,Test.eval,Bin.eval,ax,by',hz,h,sub,div]

set_option maxHeartbeats 1000000 in
theorem pick_eval (ik : i.eval args = some k) (ax : a.eval args = some x)
    (by' : b.eval args = some y) (cz : c.eval args = some z)
    (wx : x < 2^256) (wy : y < 2^256) (wz : z < 2^256) :
    (pick i a b c).eval args = [x,y,z][k]? := by
  unfold pick
  dsimp only
  repeat' split
  all_goals
    first
    | (rename_i h; obtain ⟨rfl, rfl⟩ := h)
    | subst a
    | subst b
    | skip
  all_goals
    try simp only [eval,Option.some.injEq] at ax by' cz
    try subst_vars
    match k with
    | 0 | 1 | 2 => simp_all [eval,Test.eval,Bin.eval,mul,add,div]
    | n+3 =>
      have h : ¬ (n+3 < 3) := by omega
      simp [eval,Test.eval,Bin.eval,ik,div,h]

end FormalEVM.DSL.Checked.Expr
