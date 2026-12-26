import Hence.Core.Tactic.Derived

/-! Bounds of a share `c*r/b` as linear facts, so that they also count where the share stands in a sum. -/
namespace Hence.Core.Tactic
open Lean Meta

/-- Who gives back `r` of `b` parts of `c`, where a part is worth at least 1, takes at least as much more as `c` is
above `b`: the rest `c - c*r/b` is at least `b - r`. -/
theorem share_high {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (k : b ≤ c) : a/b + b ≤ c + r := by
  obtain ⟨x,rfl⟩ := Nat.le.dest h
  obtain ⟨y,rfl⟩ := Nat.le.dest k
  have : a/(r+x) ≤ y+r := Nat.div_le_of_le_mul (by
    rw [e]
    have : (r+x)*(y+r) = (r+x+y)*r + x*y := by simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
    omega)
  omega
theorem share_high' {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (k : b ≤ c) (pos : 1 ≤ a) : (a-1)/b + 1 + b ≤ c + r := by
  obtain ⟨x,rfl⟩ := Nat.le.dest h
  obtain ⟨y,rfl⟩ := Nat.le.dest k
  have le : a ≤ (r+x)*(y+r) := by
    rw [e]
    have : (r+x)*(y+r) = (r+x+y)*r + x*y := by simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
    omega
  have : (a-1)/(r+x) < y+r := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.sub_lt pos Nat.one_pos) le)
  omega
/-- The same where a part is worth at least one `k`-th: `k` times what is taken is at most `r` above `k*c - b`. -/
theorem share_high_multiple {a b c r v k : Nat} (e : a = c*r) (h : r ≤ b) (g : b ≤ v) (f : v = k*c) : k*(a/b) + b ≤ k*c + r :=
  Nat.le_trans (Nat.add_le_add_right (Nat.mul_div_le_mul_div_assoc k a b) b)
    (share_high (by rw [e,Nat.mul_assoc]) h (f ▸ g))
theorem share_low {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (k : c ≤ b) : c + r ≤ a/b + b := by
  rcases Nat.lt_or_ge (c+r) b with small | large
  · exact Nat.le_trans (Nat.le_of_lt small) (Nat.le_add_left _ _)
  · obtain ⟨d,hd⟩ := Nat.le.dest large
    obtain ⟨x,rfl⟩ := Nat.le.dest h
    rcases Nat.eq_zero_or_pos (r+x) with z | pos
    · exact Nat.le_trans (by omega) (Nat.zero_le _)
    · have hc : c = d+x := by omega
      have hr : d ≤ r := by omega
      have : d ≤ a/(r+x) := (Nat.le_div_iff_mul_le pos).mpr (by
        rw [e,hc,Nat.mul_add,Nat.add_mul,Nat.mul_comm d x]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left x hr) _)
      omega
theorem share_low' {a b c r : Nat} (e : a = c*r) (h : r ≤ b) (k : c ≤ b) : c + r ≤ (a-1)/b + 1 + b := by
  have low := share_low e h k
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · rw [Nat.div_zero] at low; omega
  · have : a/b ≤ (a-1)/b + 1 := by
      rw [← Nat.add_div_right _ pos]; exact Nat.div_le_div_right (by omega)
    omega
theorem share_multiple {a b c r v k : Nat} (e : a = c*r) (h : r ≤ v) (f : v = k*b) : a/b ≤ k*c :=
  Nat.div_le_of_le_mul (by
    rw [e]; refine Nat.le_trans (Nat.mul_le_mul_left c h) (Nat.le_of_eq ?_); rw [f]; ac_rfl)
theorem share_multiple' {a b c r v k : Nat} (e : a = c*r) (h : r ≤ v) (f : v = k*b) (pos : 1 ≤ a) : (a-1)/b + 1 ≤ k*c :=
  Nat.div_lt_of_lt_mul (by
    have : a ≤ b*(k*c) := by
      rw [e]; refine Nat.le_trans (Nat.mul_le_mul_left c h) (Nat.le_of_eq ?_); rw [f]; ac_rfl
    omega)

/-- `k` with `v = k*b`, for a number `k` above 1. -/
private def times? (v b : Expr) : M (Option (Expr × Expr)) := do
  let ((p,r),_) ← (do return ((← Mono.reify v).norm,(← Mono.reify b).norm) : Mono.R _).run #[]
  let (some (m,_),some (n,_)) := (p.head?,r.head?) | return none
  if n = 0 || m/n < 2 then return none
  let k := mkNatLit (m/n)
  return (← Mono.equal? v (mkNatMul k b)).map (k,·)

/-- What is known to be at least `r`. If `r` is a sum with a number, also what follows from the bounds of the other part:
`supply ≤ 10^6*assets` says that `supply + 10^6 ≤ 10^6*assets + 10^6`, and that is a multiple of `assets + 1`. -/
private def above (r : Expr) : M (Array (Expr × Expr)) := do
  let known := (← get).above.getD r #[]
  let some (x,y) := bin? r ``HAdd.hAdd | return known
  if (lit? y).isSome then
    return known ++ ((← get).above.getD x #[]).map fun (v,h) =>
      (mkNatAdd v y,mkApp4 (mkConst ``Nat.add_le_add_right) x v h y)
  if (lit? x).isSome then
    return known ++ ((← get).above.getD y #[]).map fun (v,h) =>
      (mkNatAdd x v,mkApp4 (mkConst ``Nat.add_le_add_left) y v h x)
  return known

/-- The bounds of `a/b` that follow from comparisons in the table. No question goes to the solver. -/
def shareBounds (a b : Expr) : M (Array Expr) := do
  let up := match bin? a ``HSub.hSub with
    | some (A,k) => if lit? k == some 1 then some A else none
    | none => none
  let A := up.getD a
  let mut out := #[]
  let mut low : Array (Expr × Expr) := #[]
  for (c,r) in ← factorPairs A b do
    if (lit? c).isSome || (lit? r).isSome then continue
    let some e ← Mono.equal? A (mkNatMul c r) | continue
    if let some h ← quickLe r b then
      if let some k ← quickLe b c then
        if up.isNone then out := out.push (mkAppN (mkConst ``share_high) #[a,b,c,r,e,h,k])
        else if let some pos ← quickLe (mkNatLit 1) A then out := out.push (mkAppN (mkConst ``share_high') #[A,b,c,r,e,h,k,pos])
      else
        if up.isNone then
          for (v,g) in ← above b do
            let some (k,f) ← times? v c | continue
            out := out.push (mkAppN (mkConst ``share_high_multiple) #[a,b,c,r,v,k,e,h,g,f])
            break
        if low.contains (r,c) then continue -- the same bound with the factors in the other order
        let some k ← quickLe c b | continue
        low := low.push (c,r)
        out := out.push (mkAppN (mkConst (if up.isNone then ``share_low else ``share_low')) #[A,b,c,r,e,h,k])
    else
      for (v,h) in ← above r do
        let some (k,f) ← times? v b | continue
        if up.isNone then out := out.push (mkAppN (mkConst ``share_multiple) #[a,b,c,r,v,k,e,h,f])
        else if let some pos ← quickLe (mkNatLit 1) A then out := out.push (mkAppN (mkConst ``share_multiple') #[A,b,c,r,v,k,e,h,f,pos])
        break
  return out

end Hence.Core.Tactic
