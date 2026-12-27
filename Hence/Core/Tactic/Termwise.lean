import Hence.Core.Tactic.Canonical

/-! Polynomials compared term by term.

`x^4 + 3*a*x^5 ≤ 27*b*x^5 + 81*a*b*x^8` holds for positive `b`, because each term on the left has its own term
on the right with the same factors and more of them. A further factor does no harm if it is positive or if the
term has it already: either all these factors are positive, or the left term is zero. The term on the right may
also have fewer factors, if a bound is known for the others and the coefficient pays for them: `x^3*y ≤ 2^44*x^3`
for `y ≤ 2^40`. -/
namespace Hence.Core.Tactic
open Lean Meta

namespace Mono

/-- A coefficient, the factors that both monomials have, those that the right one has more and those that it lacks. -/
abbrev Pairs := List (Nat × List Nat × List Nat × List Nat)

/-- What the factors are at most, by the bounds of the atoms. -/
def most (caps : List (Nat × Nat)) (d : List Nat) : Nat := d.foldr (fun i n => (caps.lookup i).getD 0 * n) 1

def smaller : Pairs → P
  | [] => []
  | (c,l,_,d) :: w => insert c (merge d l) (smaller w)
def larger (caps : List (Nat × Nat)) (rest : P) : Pairs → P
  | [] => rest
  | (c,l,r,d) :: w => insert (c*most caps d) (merge l r) (larger caps rest w)
/-- The further factors are positive or occur on the left, and the missing ones have a bound. -/
def fine (ones : List Nat) (caps : List (Nat × Nat)) (w : Pairs) : Bool := w.all fun (_,l,r,d) =>
  (r.all fun i => ones.contains i || l.contains i || d.contains i) && d.all fun i => (caps.lookup i).isSome

variable (ρ : List Nat)

def Positive : List Nat → Prop
  | [] => True
  | i :: l => 0 < look ρ i ∧ Positive l

def Capped : List (Nat × Nat) → Prop
  | [] => True
  | (i,n) :: l => look ρ i ≤ n ∧ Capped l

variable {ρ}

theorem Capped.at {caps : List (Nat × Nat)} (h : Capped ρ caps) {i n : Nat} (m : caps.lookup i = some n) : look ρ i ≤ n := by
  induction caps with
  | nil => cases m
  | cons p l ih =>
    obtain ⟨j,k⟩ := p
    rw [List.lookup_cons] at m
    split at m
    · next e => cases m; rw [beq_iff_eq.mp e]; exact h.1
    · exact ih h.2 m

theorem most_le {caps : List (Nat × Nat)} (h : Capped ρ caps) : ∀ d : List Nat, (d.all fun i => (caps.lookup i).isSome) = true →
    prod ρ d ≤ most caps d
  | [], _ => Nat.le_refl 1
  | i :: d, ok => by
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨n,e⟩ := Option.isSome_iff_exists.mp ok.1
    rw [prod_cons]
    show _ ≤ (caps.lookup i).getD 0 * most caps d
    rw [e]
    exact Nat.mul_le_mul (h.at e) (most_le h d ok.2)

theorem Positive.at {ones : List Nat} (h : Positive ρ ones) {i : Nat} (m : i ∈ ones) : 0 < look ρ i := by
  induction ones with
  | nil => cases m
  | cons j l ih => cases m with
    | head => exact h.1
    | tail _ m => exact ih h.2 m

theorem prod_pos {l : List Nat} (h : ∀ i ∈ l, 0 < look ρ i) : 0 < prod ρ l := by
  induction l with
  | nil => exact Nat.one_pos
  | cons i l ih => rw [prod_cons]; exact Nat.mul_pos (h i List.mem_cons_self) (ih fun j m => h j (List.mem_cons_of_mem _ m))

theorem prod_factor {l : List Nat} (h : 0 < prod ρ l) {i : Nat} (m : i ∈ l) : 0 < look ρ i := by
  induction l with
  | nil => cases m
  | cons j l ih =>
    rw [prod_cons] at h
    cases m with
    | head => exact Nat.pos_of_mul_pos_right h
    | tail _ m => exact ih (Nat.pos_of_mul_pos_left h) m

theorem smaller_le {ones : List Nat} {caps : List (Nat × Nat)} (pos : Positive ρ ones) (top : Capped ρ caps) (rest : P) :
    ∀ w : Pairs, fine ones caps w = true → sum ρ (smaller w) ≤ sum ρ (larger caps rest w)
  | [], _ => Nat.zero_le _
  | (c,l,r,d) :: w, ok => by
    rw [fine,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [smaller,larger,insert_sum,insert_sum,merge_prod,merge_prod,Nat.mul_assoc]
    refine Nat.add_le_add (Nat.mul_le_mul_left c ?_) (smaller_le pos top rest w ok.2)
    by_cases z : 0 < prod ρ d * prod ρ l
    · refine Nat.mul_le_mul (most_le top d ok.1.2) (Nat.le_mul_of_pos_right _ (prod_pos fun i m => ?_))
      have := List.all_eq_true.mp ok.1.1 i m
      rw [Bool.or_eq_true,Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,List.contains_iff_mem] at this
      exact this.elim (·.elim pos.at (prod_factor (Nat.pos_of_mul_pos_left z))) (prod_factor (Nat.pos_of_mul_pos_right z))
    · rw [Nat.eq_zero_of_not_pos z]; exact Nat.zero_le _

theorem termwise (ρ : List Nat) (e f : E) (ones : List Nat) (caps : List (Nat × Nat)) (w : Pairs) (rest : P)
    (left : e.norm = smaller w) (right : f.norm = larger caps rest w) (ok : fine ones caps w = true)
    (pos : Positive ρ ones) (top : Capped ρ caps) : e.den ρ ≤ f.den ρ := by
  rw [← E.norm_sum,← E.norm_sum,left,right]; exact smaller_le pos top rest w ok

/-- Finds for every term on the left terms on the right that cover it. Long terms choose first, and each takes
the shortest one that fits. With `caps` a term can also drop factors, and it takes where it needs the smallest part. -/
def pairs? (ones : List Nat) (caps : List (Nat × Nat)) (p q : P) : Option (Pairs × P) := Id.run do
  let mut left := q
  let mut out : Pairs := []
  for (c,l) in p.toArray.qsort (fun a b => b.2.length < a.2.length) do
    let mut need := c
    for _ in [0:q.length] do
      if need = 0 then break
      let best := left.foldl (init := (none : Option (Nat × List Nat × List Nat × List Nat × Nat))) fun best (d,m) =>
        let more := l.foldl List.erase m
        let gone := m.foldl List.erase l
        let cost := most caps gone
        if d = 0 || !more.all (fun i => ones.contains i || l.contains i) || !gone.all (fun i => (caps.lookup i).isSome) then best
        else if d < cost then best
        else if best.all fun (_,m',_,gone',cost') => if gone.isEmpty && gone'.isEmpty then m.length < m'.length
          else gone.isEmpty || !gone'.isEmpty && cost'/d < cost/d then some (d,m,more,gone,cost) else best
      let some (d,m,more,gone,cost) := best | return none
      let k := if cost = 0 then need else min need (d/cost)
      need := need - k
      out := (k,gone.foldl List.erase l,more,gone) :: out
      left := left.map fun t => if t.2 == m then (t.1-k*cost,m) else t
    if need != 0 then return none
  return some (out,left.filter (·.1 != 0))

private def quotePairs (w : Pairs) : Expr :=
  let nat := mkConst ``Nat
  let line := mkApp (mkConst ``List [0]) nat
  let list := fun (t : Expr) (l : List Expr) =>
    l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)
  let nats := fun (l : List Nat) => list nat (l.map mkRawNatLit)
  let two := mkApp2 (mkConst ``Prod [0,0]) line line
  let three := mkApp2 (mkConst ``Prod [0,0]) line two
  list (mkApp2 (mkConst ``Prod [0,0]) nat three) (w.map fun (c,l,r,d) =>
    mkApp4 (mkConst ``Prod.mk [0,0]) nat three (mkRawNatLit c) (mkApp4 (mkConst ``Prod.mk [0,0]) line two (nats l)
      (mkApp4 (mkConst ``Prod.mk [0,0]) line line (nats r) (nats d))))

private def quoteCaps (caps : List (Nat × Nat)) : Expr :=
  let nat := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [0,0]) nat nat
  caps.foldr (fun (i,n) r => mkApp3 (mkConst ``List.cons [0]) pair
    (mkApp4 (mkConst ``Prod.mk [0,0]) nat nat (mkRawNatLit i) (mkRawNatLit n)) r) (mkApp (mkConst ``List.nil [0]) pair)

end Mono

theorem termwise_by {a b u v : Nat} (h : u ≤ v) (t : a+v ≤ b+u) : a ≤ b := by omega

/-- `a ≤ b` for polynomials, term by term. -/
def termwise? (a b : Expr) : M (Option Expr) := do
  if (lit? b).isSome then return none
  let ((e,f),as) ← (do return (← Mono.reify a,← Mono.reify b) : Mono.R (Mono.E × Mono.E)).run #[]
  let (p,q) := (e.norm,f.norm)
  if p.isEmpty || q.isEmpty || 60 < p.length || 60 < q.length then return none
  -- without a product the linear solver decides it
  unless p.any fun t => 1 < t.2.length do return none
  let mut ones := []
  let mut proofs := []
  for i in [0:as.size] do
    let (n,h) ← lo as[i]!
    if 0 < n then
      ones := i :: ones
      proofs := mkAppN (mkConst ``pos_of_lo) #[as[i]!,mkNatLit n,h,mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)] :: proofs
  let mut caps := []
  let mut tops := []
  let mut found := Mono.pairs? ones [] p q
  if found.isNone then
    for i in [0:as.size] do
      if let some (n,h) ← hi as[i]! then
        caps := (i,n) :: caps
        tops := (n,h) :: tops
    found := Mono.pairs? ones caps p q
    -- only the bounds that are used
    let used (i : Nat) := found.any fun (w,_) => w.any fun (_,_,_,d) => d.contains i
    let both := (caps.zip tops).filter fun (c,_) => used c.1
    (caps,tops) := (both.map (·.1),both.map (·.2))
  let some (w,rest) := found | return none
  let nats := (ones.map mkRawNatLit).foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) a r)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
  let P := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat)))
  let same (p : Mono.P) := mkApp2 (mkConst ``Eq.refl [1]) P (Mono.quoteP p)
  let positive (i : Nat) := mkNatLT (mkNatLit 0) as[i]!
  let hyp := ones.foldr (fun i r => mkApp2 (mkConst ``And) (positive i) r) (mkConst ``True)
  let below (i n : Nat) := mkNatLE as[i]! (mkNatLit n)
  let top := caps.foldr (fun (i,n) r => mkApp2 (mkConst ``And) (below i n) r) (mkConst ``True)
  let type ← mkArrow hyp (← mkArrow top (mkNatLE a b))
  let pf := fun atoms => mkAppN (mkConst ``Mono.termwise) #[atoms,e.quote,f.quote,nats,Mono.quoteCaps caps,Mono.quotePairs w,Mono.quoteP rest,
    same p,same q,mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]
  let (_,have_) := (ones.zip proofs).foldr (fun (i,h) (t,r) =>
    (mkApp2 (mkConst ``And) (positive i) t,mkApp4 (mkConst ``And.intro) (positive i) t h r)) (mkConst ``True,mkConst ``True.intro)
  let (_,tops_) := (caps.zip tops).foldr (fun ((i,n),(_,h)) (t,r) =>
    (mkApp2 (mkConst ``And) (below i n) t,mkApp4 (mkConst ``And.intro) (below i n) t h r)) (mkConst ``True,mkConst ``True.intro)
  return some (mkApp2 (← Mono.overAtoms as type pf) have_ tops_)

/-- `a ≤ b` for polynomials from one fact `u ≤ v`, if `a+v ≤ b+u` holds term by term. -/
def termwiseBy? (a b : Expr) : M (Option Expr) := do
  let own ← Mono.atomsOf (mkNatAdd a b)
  for f in (← get).facts do
    let p ← instantiateMVars (← inferType f)
    let some (u,v) := rel? p ``LE.le | continue
    -- the linear solver uses a fact without products by itself
    unless [u,v].any fun e => (e.find? fun t => (bin? t ``HMul.hMul).any fun (x,y) => (lit? x).isNone && (lit? y).isNone).isSome do continue
    unless (← Mono.atomsOf (mkNatAdd u v)).any own.contains do continue
    if let some h ← termwise? (mkNatAdd a v) (mkNatAdd b u) then
      return some (mkAppN (mkConst ``termwise_by) #[a,b,u,v,f,h])
  return none

end Hence.Core.Tactic
