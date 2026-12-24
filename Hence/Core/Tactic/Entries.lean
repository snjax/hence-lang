import Hence.Core.Tactic.Sums

/-!
Bounds of a table entry whose index is not known.

A specification with a few coins states a cap for each of them: for the entries 0, 1 and 2. The code reads the entry
at an index `i` and has tested that `i` is at most 2. No cap speaks about this entry, but one of the three is its
own, so it is at most the greatest of them. The same holds for the sum of several entries with the same index, such
as what a pool holds of a coin and the fees in it, which often have their cap only together.
-/
namespace Hence.Core.Tactic
open Lean Meta

namespace Entries

theorem first {f : Nat → Nat} {b : Nat} (h : f 0 ≤ b) : ∀ k, k ≤ 0 → f k ≤ b := fun k le => by
  rw [Nat.le_zero.mp le]; exact h
theorem next {f : Nat → Nat} {b n m : Nat} (all : ∀ k, k ≤ n → f k ≤ b) (h : f m ≤ b) (e : Nat.beq (n+1) m = true) :
    ∀ k, k ≤ m → f k ≤ b := fun k le => by
  have e := Nat.eq_of_beq_eq_true e
  subst e
  rcases Nat.lt_or_eq_of_le le with l | l
  · exact all k (Nat.le_of_lt_succ l)
  · rw [l]; exact h
theorem here {f : Nat → Nat} {b n i : Nat} (all : ∀ k, k ≤ n → f k ≤ b) (h : i ≤ n) : f i ≤ b := all i h

private def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- The keys of a list that are no literals. -/
private partial def open_ (keys : Expr) (out : Array Expr := #[]) : Array Expr :=
  if keys.isAppOfArity ``List.cons 3 then
    let k := keys.getArg! 1
    open_ (keys.getArg! 2) (if (lit? k).isSome || out.contains k then out else out.push k)
  else out

/-- The entries of tables in `e` by their unknown index. -/
private def byIndex (e : Expr) : Array (Expr × Array Expr) := Id.run do
  let mut out : Array (Expr × Array Expr) := #[]
  for x in (heads (fun e => e.getAppFn.isFVar && e.getAppNumArgs = 2 && (e.getArg! 1).isAppOfArity ``List.cons 3) e).toArray do
    for i in open_ (x.getArg! 1) do
      match out.findIdx? (·.1 == i) with
      | some k => out := out.modify k fun (i,xs) => (i,xs.push x)
      | none => out := out.push (i,#[x])
  return out

/-- The least known bound of a sum, also one that the facts give only for the whole. -/
private def least (x : Expr) (parts : Array Expr) : M (Option (Nat × Expr)) := do
  let some (whole,p) ← hi x | return none
  let mut top := 0
  for a in parts do if let some (n,_) ← hi a then top := max top n
  if top < whole then if let some h ← linear (mkNatLE x (mkNatLit top)) then return some (top,h)
  return some (whole,p)

end Entries

open Entries in
/-- Puts bounds of the entries in `e` with an unknown index into the table. The answer is whether there is a new one. -/
def recordEntries (e : Expr) : M Bool := do
  let mut found := false
  for (i,xs) in byIndex e do
    let some (n,le) ← hi i | continue
    -- a specification states them one by one
    if 7 < n then continue
    let sum := xs.foldl (init := none) fun (s : Option Expr) x => some ((s.map (mkNatAdd · x)).getD x)
    let sums := match sum with | some s => if xs.size > 1 then #[(s,xs)] else #[] | none => #[]
    for (x,parts) in xs.map (fun x => (x,#[x])) ++ sums do
      let tag := mkApp (mkConst `entry) x
      if (← get).asked.contains tag then continue
      modify fun s => {s with asked := s.asked.insert tag none}
      let place (k : Nat) (e : Expr) := e.replace fun t => if t == i then some (mkNatLit k) else none
      let mut all : Array (Nat × Expr) := #[]
      for k in [0:n+1] do
        let some r ← least (place k x) (parts.map (place k)) | break
        all := all.push r
      unless all.size = n+1 do continue
      let top := all.foldl (fun m (b,_) => max m b) 0
      if let some (old,_) ← hi x then if old ≤ top then continue
      let f := Expr.lam `k (mkConst ``Nat) ((x.replace fun t => if t == i then some (.bvar 0) else none)) .default
      let b := mkNatLit top
      let at_ (k : Nat) := mkApp5 (mkConst ``hi_weaken) (place k x) (mkNatLit all[k]!.1) b all[k]!.2 Entries.yes
      let mut proof := mkApp3 (mkConst ``first) f b (at_ 0)
      for k in [1:n+1] do
        proof := mkAppN (mkConst ``next) #[f,b,mkNatLit (k-1),mkNatLit k,proof,at_ k,Entries.yes]
      let h := mkAppN (mkConst ``here) #[f,b,mkNatLit n,i,proof,le]
      found := true
      let p := mkExpectedPropHint h (mkNatLE x b)
      modify fun s => {s with
        facts := s.facts.push p
        above := s.above.insert x ((s.above.getD x #[]).push (b,p))
        hi := s.hi.filter fun t _ => (t.find? (· == x)).isNone}
  return found

/-- `e ≤ n` for a number `n`, with bounds of the entries in `e` that have an unknown index. -/
def entriesLe? (e n : Expr) : M (Option Expr) := do
  if (lit? n).isNone then return none
  unless ← recordEntries e do return none
  if let some p ← quickLe e n then return some p
  linear (mkNatLE e n)

end Hence.Core.Tactic
