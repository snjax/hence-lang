import Hence.Core.Tactic.Compare
import Hence.Core.Tactic.Derived

/-! Comparisons that lead through a number which the goal does not name. -/
namespace Hence.Core.Tactic
open Lean Meta

theorem dividend_reaches {d x D X k : Nat} (e : x = X) (f : d = k*D) (h : k ≤ X/D) : d ≤ x := by
  rw [e,f]; exact Nat.le_trans (Nat.mul_le_mul_right D h) (Nat.div_mul_le_self X D)
theorem dividend_misses {d x D X k : Nat} (e : x = X) (f : d = k*D) (pos : 0 < D) (h : X/D < k) : x < d := by
  rw [e,f]; exact (Nat.div_lt_iff_lt_mul pos).mp h

/-- `d ≤ x` says that the quotient `x/d` is not zero, and `7*d ≤ x` that it is at least 7. If the facts speak of this
quotient, inside of a sum for example, the linear solver can answer the question about it. The same for `x < d`. -/
def byQuotient (t : Expr) : M (Option Expr) := do
  let some (d,x,strict) := ((rel? t ``LE.le).map fun (d,x) => (d,x,false)) <|> (rel? t ``LT.lt).map fun (x,d) => (d,x,true)
    | return none
  if (lit? d).isSome || (lit? x).isSome then return none
  let mut quotients : ExprSet := {}
  for f in (← get).facts do
    quotients := heads (fun e => (bin? e ``HDiv.hDiv).any (lit? ·.2 |>.isNone)) (← instantiateMVars (← inferType f)) quotients
  for q in quotients.toArray do
    let some (X,D) := bin? q ``HDiv.hDiv | continue
    let some e ← Mono.equal? x X | continue
    let ((p,r),_) ← (do return ((← Mono.reify d).norm,(← Mono.reify D).norm) : Mono.R _).run #[]
    let (some (m,_),some (n,_)) := (p.head?,r.head?) | continue
    let k := if n = 0 then 0 else m/n
    if k = 0 then continue
    let K := mkNatLit k
    let some f ← Mono.equal? d (mkNatMul K D) | continue
    if strict then
      let some h ← linear (mkNatLT q K) | continue
      let some pos ← linear (mkNatLT (mkNatLit 0) D) | continue
      return some (mkAppN (mkConst ``dividend_misses) #[d,x,D,X,K,e,f,pos,h])
    let some h ← linear (mkNatLE K q) | continue
    return some (mkAppN (mkConst ``dividend_reaches) #[d,x,D,X,K,e,f,h])
  return none

theorem through_middle {A B P Q a b u v x y : Nat} (eA : A = a*v) (eB : B = b*u) (eP : P = x*v) (eQ : Q = y*u)
    (le : P ≤ Q) (pos : 0 < y) (h : a*y ≤ b*x) : A ≤ B := by
  subst eA eB eP eQ
  rcases Nat.eq_zero_or_pos x with rfl | some_
  · rw [Nat.mul_zero] at h
    have : a = 0 := (Nat.mul_eq_zero.mp (Nat.le_zero.mp h)).resolve_right (Nat.ne_of_gt pos)
    rw [this,Nat.zero_mul]; exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos some_ pos)
    calc a*v*(x*y) = (a*y)*(x*v) := by ac_rfl
      _ ≤ (b*x)*(y*u) := Nat.mul_le_mul h le
      _ = b*u*(x*y) := by ac_rfl

theorem factor_reached {P Q y u : Nat} (eQ : Q = y*u) (le : P ≤ Q) (pos : 0 < P) : 0 < y :=
  Nat.pos_of_ne_zero fun z => by rw [eQ,z,Nat.zero_mul] at le; omega

/-- `0 < y`, also if only the product `Q = y*u` is known not to be zero. -/
private def positive (P Q y u le eQ : Expr) : M (Option Expr) := do
  if let some h ← linear (mkNatLT (mkNatLit 0) y) then return some h
  let some h ← linear (mkNatLT (mkNatLit 0) P) | return none
  return some (mkAppN (mkConst ``factor_reached) #[P,Q,y,u,eQ,le,h])

/-- `a*v ≤ b*u` through a third fraction: a fact says `x*v ≤ y*u`, and `a*y ≤ b*x` can be proved. So a part of a debt
that is `a` of `x` has a collateral that is `b` of `y`, and the limit of the whole holds for the part. The factors have
to stand in the goal and in the fact, and there are at most `tries` questions. -/
def throughMiddle (A B : Expr) (tries : Nat := 4) : M (Option Expr) := do
  if (lit? A).isSome || (lit? B).isSome then return none
  let one := mkNatLit 1
  let all (e : Expr) : M (Array (Expr × Expr)) := return #[(one,e)] ++ (← splits e).filter fun (x,_) => lit? x != some 1
  let mut left := tries
  let (goalA,goalB) := (← all A,← all B)
  for f in (← get).facts do
    let some (P,Q) := rel? (← instantiateMVars (← inferType f)) ``LE.le | continue
    if (lit? P).isSome || (lit? Q).isSome || P == A || Q == B then continue
    let (factP,factQ) := (← all P,← all Q)
    for (v,a) in goalA do
      let some (_,x) := factP.find? (·.1 == v) | continue
      for (u,b) in goalB do
        -- Without a common factor this is a chain of comparisons, which the linear solver sees.
        if lit? v == some 1 && lit? u == some 1 then continue
        let some (_,y) := factQ.find? (·.1 == u) | continue
        if (lit? y).isSome || (lit? x).isSome || x == a || y == b then continue
        if left = 0 then return none
        left := left-1
        let some eQ ← Mono.equal? Q (mkNatMul y u) | continue
        let some h ← proveLe (mkNatMul a y) (mkNatMul b x) | continue
        let some pos ← positive P Q y u f eQ | continue
        let (some eA,some eB) := (← Mono.equal? A (mkNatMul a v),← Mono.equal? B (mkNatMul b u)) | continue
        let some eP ← Mono.equal? P (mkNatMul x v) | continue
        return some (mkAppN (mkConst ``through_middle) #[A,B,P,Q,a,b,u,v,x,y,eA,eB,eP,eQ,f,pos,h])
  return none

end Hence.Core.Tactic
