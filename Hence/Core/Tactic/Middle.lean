import Hence.Core.Tactic.Compare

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

end Hence.Core.Tactic
