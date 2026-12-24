import Hence.Core.Tactic.Canonical

/-! There and back through a price.

`shares = amount*supply/assets`, and then `back = shares*assets/supply`. The product `assets*(X/assets)` is at most `X`,
and here `X` is `supply*amount`: so `back ≤ amount`. Two quotients that are rounded up give no less than there was.
The rule looks only at quotients in the comparison itself, with another quotient by its own divisor in the dividend. -/
namespace Hence.Core.Tactic
open Lean Meta

section
variable {N A X Y c R z w r : Nat}
theorem return_most (h : N = A*(X/A)*c+R) (m : c*X+R = z*w) : N ≤ z*w := by
  rw [h,← m,Nat.mul_comm c X]; exact Nat.add_le_add_right (Nat.mul_le_mul_right c (Nat.mul_div_le X A)) R
theorem return_least (h : N = A*(X/A)*c+R) (pos : 0 < A) (y : Y ≤ X+1) (m : c*Y+R = z*w+r+A*c) : z*w ≤ N := by
  have : Y ≤ A*(X/A)+A := by
    have := Nat.lt_mul_div_succ X pos
    rw [Nat.mul_succ] at this; omega
  have := Nat.mul_le_mul_right c this
  rw [Nat.add_mul,Nat.mul_comm Y c] at this
  omega
theorem before_after (Y : Nat) : Y ≤ Y-1+1 := by omega
theorem return_floor_most (h : N ≤ z*w) : N/z ≤ w := by
  rcases Nat.eq_zero_or_pos z with rfl | pos
  · rw [Nat.div_zero]; exact Nat.zero_le w
  · exact Nat.div_le_of_le_mul h
theorem return_floor_least (h : z*w ≤ N) (pos : 0 < z) : w ≤ N/z :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_comm w z ▸ h)
theorem return_ceil_most (h : N ≤ z*w) : (N-1)/z ≤ w-1 := by
  rcases Nat.eq_zero_or_pos z with rfl | pos
  · rw [Nat.div_zero]; exact Nat.zero_le _
  · cases w with
    | zero => rw [Nat.mul_zero] at h; rw [Nat.le_zero.mp h,Nat.zero_sub,Nat.zero_div]; exact Nat.zero_le _
    | succ w => 
      rw [Nat.add_sub_cancel]
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
      have := Nat.mul_pos pos (Nat.succ_pos w)
      rw [Nat.mul_comm w.succ]; change N ≤ z*w.succ at h; omega
theorem return_ceil_least (h : z*w ≤ N) (pos : 0 < z) : w ≤ (N-1)/z+1 := by
  cases w with
  | zero => exact Nat.zero_le _
  | succ w => exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_succ] at h; rw [Nat.mul_comm]; omega))
end

private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as
private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def without? (l : List Nat) : List Nat → Option (List Nat)
  | [] => some l
  | i :: k => if l.contains i then without? (l.erase i) k else none

/-- What stands in `P` beside the first term of `d`, and beside the atom `q` too if there is one. -/
private def beside? (P d : Expr) (q : Option Expr := none) : MetaM (Option Expr) := do
  let ((x,y),as) ← (do return (← Mono.reify P,← Mono.reify d) : Mono.R (Mono.E × Mono.E)).run #[]
  let some (c,k) := y.norm.head? | return none
  if c = 0 then return none
  let k ← match q with
    | none => pure k
    | some q => match as.findIdx? (· == q) with | some i => pure (i :: k) | none => return none
  let ws := x.norm.filterMap fun (n,l) => if n % c = 0 then (without? l k).map (n/c,·) else none
  return if ws.isEmpty then none else some (Mono.build as ws)

/-- `w` with a proof of `P = z*w`. -/
private def times? (P z : Expr) : MetaM (Option (Expr × Expr)) := do
  let some w ← beside? P z | return none
  return (← Mono.equal? P (mkNatMul z w)).map (w,·)

/-- `w` and `r` with a proof of `P = z*w + r + l`. -/
private def least? (P z l : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some M ← Mono.minus? P l | return none
  let some w ← beside? M z | return none
  let some r ← Mono.minus? M (mkNatMul z w) | return none
  return (← Mono.equal? P (mkNatAdd (mkNatAdd (mkNatMul z w) r) l)).map (w,r,·)

private def positive? (e : Expr) : M (Option Expr) := do
  let (l,p) ← lo e
  return if 0 < l then some (C ``pos_of_lo #[e,mkNatLit l,p,yes]) else none

/-- `a` for `a-1`. -/
private def before? (e : Expr) : Option Expr := (bin? e ``HSub.hSub).bind fun (a,k) => if lit? k == some 1 then some a else none

/-- The bounds of `t` by what was there before, if `t` goes back through a price. -/
private def returned (t : Expr) : M (Array Expr) := do
  let some (D,z) := bin? t ``HDiv.hDiv | return #[]
  let up := before? D
  let N := up.getD D
  if (bin? N ``HSub.hSub).isSome then return #[]
  let mut out := #[]
  for q in ← Mono.atomsOf N do
    let some (X,A) := bin? q ``HDiv.hDiv | continue
    if (lit? A).isSome && (lit? z).isSome then continue
    let some c ← beside? N A (some q) | continue
    let whole := mkNatMul (mkNatMul A q) c
    let some R ← Mono.minus? N whole | continue
    let some h ← Mono.equal? N (mkNatAdd whole R) | continue
    match before? X with
    | none =>
      let some (w,m) ← times? (mkNatAdd (mkNatMul c X) R) z | continue
      let le := C ``return_most #[N,A,X,c,R,z,w,h,m]
      out := out.push (C (if up.isSome then ``return_ceil_most else ``return_floor_most) #[N,z,w,le])
    | some Y =>
      let some (w,r,m) ← least? (mkNatAdd (mkNatMul c Y) R) z (mkNatMul A c) | continue
      let (some a,some p) := (← positive? A,← positive? z) | continue
      let le := C ``return_least #[N,A,X,Y,c,R,z,w,r,h,a,mkApp (mkConst ``before_after) Y,m]
      out := out.push (C (if up.isSome then ``return_ceil_least else ``return_floor_least) #[N,z,w,le,p])
  return out

/-- Quotients of `e` outside of other quotients, whose dividend has a quotient too. -/
private partial def outer (e : Expr) (out : Array Expr := #[]) : Array Expr :=
  if let some (n,_) := bin? e ``HDiv.hDiv then
    if out.contains e || (n.find? fun t => (bin? t ``HDiv.hDiv).isSome).isNone then out else out.push e
  else match (bin? e ``HAdd.hAdd <|> bin? e ``HMul.hMul <|> bin? e ``HSub.hSub) with
    | some (a,b) => outer b (outer a out)
    | none => out

/-- Bounds of the quotients in `a ≤ b` that go back through a price. -/
def returns (a b : Expr) : M (Array Expr) := do
  let mut out := #[]
  for t in outer b (outer a) do out := out ++ (← returned t)
  return out

/-- The same for a goal, which can be several comparisons of which one is enough. -/
partial def returnsIn (t : Expr) : M (Array Expr) := do
  if let .app (.app (.const ``Or _) p) q := t then return (← returnsIn p) ++ (← returnsIn q)
  let some (a,b) := rel? t ``LE.le <|> rel? t ``LT.lt | return #[]
  returns a b

end Hence.Core.Tactic
