import Hence.Core.Tactic.Digit

/-! A share that is the whole.

Whoever holds all shares gets `supply*assets/supply`. The divisor is a factor of the dividend, so the quotient is the
rest of the product. The same goes for a payment that is rounded up, `(supply*debt - 1)/supply + 1`, and for a
dividend with a remainder that is smaller than the divisor. A quotient needs a divisor that is known not to be zero. -/
namespace Hence.Core.Tactic
open Lean Meta

theorem whole_share {P d w : Nat} (h : P = d*w) (pos : 0 < d) : P/d = w := by
  rw [h,Nat.mul_div_cancel_left w pos]
theorem whole_share_more {P d w r : Nat} (h : P = d*w+r) (lt : r < d) : P/d = w := by
  rw [h,Nat.mul_add_div (Nat.zero_lt_of_lt lt),Nat.div_eq_of_lt lt,Nat.add_zero]
theorem whole_share_less {P d w k : Nat} (h : P = d*w) (some_ : 0 < k) (le : k ≤ d) : (P-k)/d = w-1 := by
  subst h
  cases w with
  | zero => rw [Nat.mul_zero,Nat.zero_sub,Nat.zero_div]
  | succ w =>
    have : d*(w+1)-k = d*w+(d-k) := by rw [Nat.mul_succ,Nat.add_sub_assoc le]
    rw [this,Nat.mul_add_div (Nat.lt_of_lt_of_le some_ le),Nat.div_eq_of_lt (Nat.sub_lt (Nat.lt_of_lt_of_le some_ le) some_)]
    rfl
theorem whole_share_rest {P d w r : Nat} (h : P = d*w+r) : P%d = r%d := by rw [h,Nat.mul_add_mod]
theorem whole_share_none {P d w : Nat} (h : P = d*w) : P%d = 0 := by rw [h,Nat.mul_mod_right]

private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

private partial def written (e : Expr) (acc : Array Expr := #[]) : Array Expr := match bin? e ``HMul.hMul with
  | some (a,b) => written b (written a acc)
  | none => acc.push e

/-- `l` without the numbers in `k`, if it contains them. -/
private def without? (l : List Nat) : List Nat → Option (List Nat)
  | [] => some l
  | i :: k => if l.contains i then without? (l.erase i) k else none

/-- `w` and `r` with `P = d*w+r` and a proof, where `d` divides no term of `r`. No `r` means `P = d*w`. -/
private def split? (P d : Expr) : MetaM (Option (Expr × Option Expr × Expr)) := do
  -- Mostly they have nothing in common, and that is quick to see.
  let some f := (written d).find? (lit? · |>.isNone) | return none
  if (P.find? (· == f)).isNone && (bin? f ``HAdd.hAdd).isNone then return none
  -- as it is written, also for a divisor that is a sum
  let fs := written P
  if let some i := fs.findIdx? (· == d) then
    let rest := fs.eraseIdxIfInBounds i
    let w := match rest[0]? with | some a => rest.foldl mkNatMul a (start := 1) | none => mkNatLit 1
    return (← Mono.equal? P (mkNatMul d w)).map (w,none,·)
  let ((x,y),as) ← (do return (← Mono.reify P,← Mono.reify d) : Mono.R (Mono.E × Mono.E)).run #[]
  let [(c,k)] := y.norm | return none
  if c = 0 || k.isEmpty then return none
  let mut whole := []
  let mut rest := []
  for (n,l) in x.norm do
    match (if n % c = 0 then without? l k else none) with
    | some l => whole := whole ++ [(n/c,l)]
    | none => rest := rest ++ [(n,l)]
  if whole.isEmpty then return none
  let w := Mono.build as whole
  if rest.isEmpty then return (← Mono.equal? P (mkNatMul d w)).map (w,none,·)
  let r := Mono.build as rest
  return (← Mono.equal? P (mkNatAdd (mkNatMul d w) r)).map (w,some r,·)

/-- `x/d`, or `x%d` with `rest`, for a dividend of which `d` is a factor. `less a b` proves `a < b` and `most a b`
proves `a ≤ b`. -/
def wholeShare? (less most : Expr → Expr → M (Option Expr)) (x d : Expr) (rest := false) : M (Option Simp.Result) := do
  if (lit? d).isSome then return none
  let zero := mkNatLit 0
  let result (e h : Expr) : Simp.Result := {expr := e, proof? := h}
  if let some (P,k) := bin? x ``HSub.hSub then
    if rest then return none
    let some (w,none,h) ← split? P d | return none
    let some pos ← less zero k | return none
    let some le ← most k d | return none
    return result (mkNatSub w (mkNatLit 1)) (C ``whole_share_less #[P,d,w,k,h,pos,le])
  let some (w,r,h) ← split? x d | return none
  match r,rest with
  | none,true => return result zero (C ``whole_share_none #[x,d,w,h])
  | some r,true => return result (mkNatMod r d) (C ``whole_share_rest #[x,d,w,r,h])
  | none,false => return (← less zero d).map fun pos => result w (C ``whole_share #[x,d,w,h,pos])
  | some r,false => return (← less r d).map fun lt => result w (C ``whole_share_more #[x,d,w,r,h,lt])

end Hence.Core.Tactic
