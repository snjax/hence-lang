import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Canonical
import Hence.Core.Tactic.Rules

/-! A number in limbs less one. The borrow goes through every part that is zero, so the code has a test of
the lower parts for each part. The rules write all parts as those of the one number `x - 1`. -/
namespace Hence.Core.Tactic
open Lean Meta EVM
variable {m n k K x a b : Nat}

/-- A part without its reduction. For `x = 0` both sides are zero. -/
theorem less_high (hk : 0 < k) : x/k - flag (x%k = 0) = (x-1)/k := by
  have e := Nat.div_add_mod x k
  have r := Nat.mod_lt x hk
  unfold flag
  split
  · next z =>
    rw [z,Nat.add_zero] at e
    by_cases q : x/k = 0
    · rw [q] at e ⊢; subst e; simp
    · have pos : 0 < x/k := Nat.pos_of_ne_zero q
      have := Nat.mul_pos hk pos
      refine (Nat.div_eq_of_lt_le ?_ ?_).symm
      · rw [Nat.sub_mul,Nat.mul_comm]; omega
      · rw [Nat.sub_add_cancel pos,Nat.mul_comm]; omega
  · next z =>
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm
    · rw [Nat.sub_zero,Nat.mul_comm]; omega
    · rw [Nat.sub_zero,Nat.add_mul,Nat.mul_comm]; omega

/-- The high part of a difference: the borrow comes from the low one. -/
theorem sub_high {y : Nat} (small : y < k) (le : y ≤ x) : x/k - flag (x%k < y) = (x-y)/k := by
  have e := Nat.div_add_mod x k
  have r := Nat.mod_lt x (Nat.lt_of_le_of_lt (Nat.zero_le y) small)
  rw [Nat.mul_comm] at e
  unfold flag
  split
  · have pos : 0 < x/k := Nat.pos_of_ne_zero fun q => by rw [q] at e; omega
    refine (Nat.div_eq_of_lt_le ?_ ?_).symm
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_add_cancel pos]; omega
  · refine (Nat.div_eq_of_lt_le ?_ ?_).symm
    · rw [Nat.sub_zero]; omega
    · rw [Nat.sub_zero,Nat.add_mul]; omega
theorem sub_high_top {y c : Nat} (small : y < k) (le : y ≤ x) : x/k + c - flag (x%k < y) = (x-y)/k + c := by
  have h := sub_high small le
  have : flag (x%k < y) ≤ x/k := by
    unfold flag; split
    · next b =>
      refine Nat.pos_of_ne_zero fun q => ?_
      have e := Nat.div_add_mod x k
      rw [q] at e; omega
    · exact Nat.zero_le _
  omega

theorem flag_high (hx : 0 < x) : flag (x%k = 0) ≤ x/k := by
  unfold flag
  split
  · next z =>
    have e := Nat.div_add_mod x k
    apply Nat.pos_of_ne_zero
    intro q; rw [q,z] at e; omega
  · exact Nat.zero_le _

theorem less_top (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) : (x/k + m - flag (x%k = 0))%m = (x-1)/k%m := by
  have le := flag_high (k := k) hx
  rw [← less_high hk,show x/k + m - flag (x%k = 0) = x/k - flag (x%k = 0) + m by omega,Nat.add_mod_right]
theorem less_part (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) : (x/k%m + m - flag (x%k = 0))%m = (x-1)/k%m := by
  have small : flag (x%k = 0) ≤ m := by unfold flag; split <;> omega
  rw [← less_top hm hk hx,Nat.add_sub_assoc small,Nat.add_sub_assoc small,Nat.mod_add_mod]

/-- The low part: the code adds `m - b`. -/
theorem less_low (hk : Nat.ble k m = true) (h : m-k ≤ x) : (x%m + k)%m = (x - (m-k))%m := by
  rw [Nat.mod_add_mod]; exact low_sub_lit m x k (Nat.le_of_ble_eq_true hk) h

/-- The same for a number less `b`, if `b` is at most one part. For `x < b` both sides are zero. -/
theorem less_high_by (hb : b ≤ k) : x/k - flag (x%k < b) = (x-b)/k := by
  by_cases hk : 0 < k
  · have e := Nat.div_add_mod x k
    have r := Nat.mod_lt x hk
    unfold flag
    split
    · next z =>
      by_cases q : x/k = 0
      · rw [q,Nat.mul_zero,Nat.zero_add] at e
        rw [q,show x-b = 0 by omega,Nat.zero_div]
      · have pos : 0 < x/k := Nat.pos_of_ne_zero q
        have := Nat.mul_pos hk pos
        have low : k ≤ k*(x/k) := Nat.le_mul_of_pos_right k pos
        refine (Nat.div_eq_of_lt_le ?_ ?_).symm
        · rw [Nat.sub_mul,Nat.mul_comm]; omega
        · rw [Nat.sub_add_cancel pos,Nat.mul_comm]; omega
    · next z =>
      refine (Nat.div_eq_of_lt_le ?_ ?_).symm
      · rw [Nat.sub_zero,Nat.mul_comm]; omega
      · rw [Nat.sub_zero,Nat.add_mul,Nat.mul_comm]; omega
  · simp [Nat.eq_zero_of_not_pos hk]

/-- `x%(m*n) < b`, where the code asks the two parts of the remainder. -/
theorem small_parts (h : Nat.beq (m*n) K = true) (hb : b ≤ m) : (x/m%n = 0 ∧ x%m < b) = (x%K < b) := by
  have h := Nat.eq_of_beq_eq_true h
  have e : x%K = x%m + m*(x/m%n) := by rw [← h,Nat.mod_mul]
  apply propext
  constructor
  · rintro ⟨z,l⟩; rw [e,z,Nat.mul_zero,Nat.add_zero]; exact l
  · intro l
    have z : x/m%n = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      have := Nat.le_mul_of_pos_right m pos
      omega
    rw [e,z,Nat.mul_zero,Nat.add_zero] at l
    exact ⟨z,l⟩

/-- All parts are zero. -/
theorem zero_parts (h : Nat.beq (m*n) K = true) : (x/m%n = 0 ∧ x%m = 0) = (x%K = 0) := by
  have e := middle_eq (U := x) (V := 0) h
  simpa using e
theorem zero_all : (x/m = 0 ∧ x%m = 0) = (x = 0) := by
  have e := parts_eq (m := m) (U := x) (V := 0)
  simpa using e

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def positive (e : Expr) : Expr := C ``lit_lt #[L 0,e,yes]

/-- `flag (x%k = 0)` for a literal `k`. -/
private def borrow? (e : Expr) : Option (Expr × Expr) := do
  let .app (.app (.const ``EVM.flag _) p) _ := e | none
  let (r,z) ← eq? p
  guard (lit? z == some 0)
  let (x,k) ← bin? r ``HMod.hMod
  guard ((lit? k).any (0 < ·))
  return (x,k)

/-- The proof of `a = x/k`. The parts of one product can have its factors in different orders. -/
private def isPart? (a x k : Expr) : MetaM (Option Expr) := do
  let some (y,k') := bin? a ``HDiv.hDiv | return none
  unless k' == k do return none
  if y == x then return some (← mkEqRefl a)
  let some h ← Mono.equal? y x | return none
  return some (← mkCongrArg (.lam `y (mkConst ``Nat) (mkNatDiv (.bvar 0) k) .default) h)

theorem less_high' (ha : a = x/k) (hk : 0 < k) : a - flag (x%k = 0) = (x-1)/k := ha ▸ less_high hk
theorem less_top' (ha : a = x/k) (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) :
    (a + m - flag (x%k = 0))%m = (x-1)/k%m := ha ▸ less_top hm hk hx
theorem less_part' (ha : a = x/k) (hm : 0 < m) (hk : 0 < k) (hx : 0 < x) :
    (a%m + m - flag (x%k = 0))%m = (x-1)/k%m := ha ▸ less_part hm hk hx

theorem less_high_by' (ha : a = x/K) (h : Nat.beq (m*n) K = true) (hb : b ≤ m) (hK : m ≤ K) :
    a - flag (x/m%n = 0 ∧ x%m < b) = (x-b)/K := by
  subst ha
  rw [← less_high_by (Nat.le_trans hb hK)]
  exact congrArg (x/K - ·) (by simp only [small_parts h hb])

/-- `a - flag (x/m%n = 0 ∧ x%m < b)` is `(x-b)/(m*n)`: the borrow of a number of one part, two parts further up. -/
private def lessHighBy? (le : Expr → Expr → M (Option Expr)) (e a f : Expr) : M (Option Simp.Result) := do
  let .app (.app (.const ``EVM.flag _) p) _ := f | return none
  let .app (.app (.const ``And _) z) l := p | return none
  let (some (u,o),some (v,b)) := (eq? z,rel? l ``LT.lt) | return none
  unless lit? o == some 0 do return none
  let (some (q,n),some (x,m)) := (bin? u ``HMod.hMod,bin? v ``HMod.hMod) | return none
  let (some N,some W) := (lit? n,lit? m) | return none
  unless 0 < N && 0 < W && q == mkNatDiv x m do return none
  let K := L (W*N)
  let some ha ← isPart? a x K | return none
  let some hb ← le b m | return none
  let r := mkNatDiv (mkNatSub x b) K
  let hK := C ``Nat.le_of_ble_eq_true #[m,K,yes]
  return some {expr := r, proof? := ← mkExpectedTypeHint (C ``less_high_by' #[m,n,K,x,a,b,ha,yes,hb,hK]) (mkNatEq e r)}

/-- `x/k - flag (x%k = 0)` is `(x-1)/k`, and the same for more than one. -/
def lessHigh? (le : Expr → Expr → M (Option Expr)) (e a b : Expr) : M (Option Simp.Result) := do
  let some (x,k) := borrow? b | lessHighBy? le e a b
  let some ha ← isPart? a x k | return none
  let r := mkNatDiv (mkNatSub x (L 1)) k
  return some {expr := r, proof? := ← mkExpectedTypeHint (C ``less_high' #[k,x,a,ha,positive k]) (mkNatEq e r)}

/-- The same for the word `e = (a+m-b)%m`, if `x` is not zero. -/
def lessPart? (pos : Expr → M (Option Expr)) (e a b m : Expr) : M (Option Simp.Result) := do
  let some (x,k) := borrow? b | return none
  let (q,rule) := match bin? a ``HMod.hMod with
    | some (q,m') => if m' == m then (q,``less_part') else (a,``less_top')
    | none => (a,``less_top')
  let some ha ← isPart? q x k | return none
  let some hx ← pos x | return none
  let r := mkNatMod (mkNatDiv (mkNatSub x (L 1)) k) m
  return some {expr := r, proof? := ← mkExpectedTypeHint (C rule #[m,k,x,q,ha,positive m,positive k,hx]) (mkNatEq e r)}

/-- `x/m%n = 0 ∧ x%m = 0` is `x%(m*n) = 0`. -/
def zeroParts? (e : Expr) : MetaM (Option Simp.Result) := do
  let .app (.app (.const ``And _) p) q := e | return none
  let (some (u,z),some (v,z')) := (eq? p,eq? q) | return none
  unless lit? z == some 0 && lit? z' == some 0 do return none
  let some (x,m) := bin? v ``HMod.hMod | return none
  let some M := lit? m | return none
  let y := mkNatDiv x m
  if u == y then
    let r := mkNatEq x z
    return some {expr := r, proof? := ← mkExpectedTypeHint (C ``zero_all #[m,x]) (← mkEq e r)}
  let some (y',n) := bin? u ``HMod.hMod | return none
  let some N := lit? n | return none
  unless y' == y do return none
  let K := L (M*N)
  let r := mkNatEq (mkNatMod x K) z
  return some {expr := r, proof? := ← mkExpectedTypeHint (C ``zero_parts #[m,n,K,x,yes]) (← mkEq e r)}

end Hence.Core.Tactic
