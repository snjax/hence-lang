import Hence.Core.Tactic.Compare

/-! The words of one number.

Where two branches of the code meet, a number of several words is known by one equation `x + M*r = V` with `x < M`.
So `x` is `V % M` and `r` is `V / M`, the form in which every other rule reads the words of a number. As a linear
equation it would give one of the words as a difference of the others, and no rule knows that form. `Whole.apart` does
the same before the facts are learned, for two words. -/
namespace Hence.Core.Tactic
open Lean Meta

private def L (n : Nat) : Expr := mkNatLit n
private def C (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst n) as

section
variable {x r M V : Nat}
theorem low_place (h : x + M*r = V) (lt : x < M) : x = V % M := by
  subst h; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
theorem high_place (h : x + M*r = V) (lt : x < M) : r = V / M := by
  subst h; rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt lt),Nat.div_eq_of_lt lt,Nat.zero_add]
end

/-- `J` for the terms `k*(J%n)` and `k*n*(J/n)`. -/
private def joined (terms : Array (Expr × Nat)) : Array (Expr × Nat) := Id.run do
  for (e,k) in terms do
    let some (J,m) := bin? e ``HMod.hMod | continue
    let some n := lit? m | continue
    let high := (mkNatDiv J m,k*n)
    if terms.contains high then return ((terms.erase (e,k)).erase high).push (J,k)
  return terms

private def total (terms : Array (Expr × Nat)) : Expr :=
  let parts := terms.map fun (e,k) => if k = 1 then e else mkNatMul (L k) e
  (parts[0]?).elim (L 0) fun first => parts[1:].foldl mkNatAdd first

/-- The words of a number that the linear equation `h` gives: the number, and equations with proofs. `terms` and `c` add
up to zero. `unknown` says which terms can get a value. -/
partial def places (h : Expr) (terms : Array (Expr × Int)) (c : Int) (unknown : Expr → Bool) :
    M (Option (Expr × Array (Expr × Expr))) := do
  for (x,k) in terms do
    unless k.natAbs = 1 && unknown x do continue
    -- the side of the unknown holds its other places, the other side the number
    let side (own : Bool) := joined <| terms.filterMap fun (e,n) =>
      if e != x && (decide (0 < n) == decide (0 < k)) == own then some (e,n.natAbs) else none
    unless c = 0 || decide (0 < c) != decide (0 < k) do continue
    let above := side true
    let M := above.foldl (fun m (_,n) => m.gcd n) 0
    -- places of a word, not the factors of a sum
    unless 2^64 < M do continue
    let number := side false ++ (if c = 0 then #[] else #[(L 1,c.natAbs)])
    let V := if c = 0 then total (side false) else if (side false).isEmpty then L c.natAbs else
      mkNatAdd (total (side false)) (L c.natAbs)
    if number.any fun (e,_) => (e.find? fun e => e == x || above.any (·.1 == e)).isSome then continue
    let some lt ← quickLe (mkNatAdd x (L 1)) (L M) | continue
    let r := total (above.map fun (e,n) => (e,n/M))
    let some h ← omega? [h] (mkNatEq (mkNatAdd x (mkNatMul (L M) r)) V) | continue
    let as := #[x,r,L M,V,h,lt]
    let low := (mkNatEq x (mkNatMod V (L M)),C ``low_place as)
    let high := (mkNatEq r (mkNatDiv V (L M)),C ``high_place as)
    -- the next place, if there are several
    let rest := above.map fun (e,n) => (e,((n/M : Nat) : Int))
    if rest.size < 2 then return some (V,#[low,high])
    let more ← places high.2 (rest.push (mkNatDiv V (L M),-1)) 0 unknown
    return some (V,#[low] ++ (more.elim #[high] (·.2)))
  return none

/-- `x = f V` as `x = f n` for a name `n` of the number, with `h : n = V`. -/
def withName (V n h : Expr) (word : Expr × Expr) : MetaM (Expr × Expr) := do
  let some (x,r) := eq? word.1 | return word
  let f := .lam `n (mkConst ``Nat) (r.replace fun e => if e == V then some (.bvar 0) else none) .default
  let e := mkNatEq x (f.beta #[n])
  return (e,← mkExpectedTypeHint (← mkEqTrans word.2 (← mkCongrArg f (← mkEqSymm h))) e)

end Hence.Core.Tactic
