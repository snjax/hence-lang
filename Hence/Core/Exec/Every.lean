import Lean

/-! A statement about every element of a long list.

A certificate has one proof for each path of the code, and a method can have thousands of paths. A list `a :: b :: …` of them,
and the proof about it, would be a term as deep as the list is long. So both are trees of halves here. That alone is not
enough, since the compiler goes one level deeper for each value of a definition, however flat its term is. `Verify.gather`
therefore gives each piece of a long list a definition of its own. -/
namespace Hence.Core

theorem Every.none {α : Type} {p : α → Prop} : ∀ x ∈ List.nil (α := α), p x := fun _ h => nomatch h

theorem Every.one {α : Type} {p : α → Prop} {a : α} (h : p a) : ∀ x ∈ List.cons a .nil, p x := fun x mem => by
  obtain rfl := List.mem_singleton.mp mem
  exact h

theorem Every.both {α : Type} {p : α → Prop} {l r : List α} (h : ∀ x ∈ l, p x) (k : ∀ x ∈ r, p x) : ∀ x ∈ List.append l r, p x :=
  fun x mem => (List.mem_append.mp mem).elim (h x) (k x)

/-- The list can be written in another way. -/
theorem Every.of {α : Type} {p : α → Prop} {l m : List α} (same : l = m) (all : ∀ x ∈ m, p x) : ∀ x ∈ l, p x := same ▸ all

open Lean Meta

/-- The lists of `xs` one after another, and the proof of `∀ x ∈ l, p x` about the whole from one for each of them. `α` is the
type of the elements. -/
partial def joined (α p : Expr) (xs : Array (Expr × Expr)) : Expr × Expr := go 0 xs.size
where
  go (from_ to : Nat) : Expr × Expr :=
    if to ≤ from_ then (mkApp (.const ``List.nil [.zero]) α,mkApp2 (.const ``Every.none []) α p) else
    if to = from_+1 then xs[from_]! else
      let half := (from_+to)/2
      let ((l,h),(r,k)) := (go from_ half,go half to)
      (mkApp3 (.const ``List.append [.zero]) α l r,mkAppN (.const ``Every.both []) #[α,p,l,r,h,k])

/-- The list of `xs`, and the proof of `∀ x ∈ xs, p x` from one proof of `p x` for each of them. -/
def every (α p : Expr) (xs : Array (Expr × Expr)) : Expr × Expr :=
  joined α p <| xs.map fun (x,proof) =>
    (mkApp3 (.const ``List.cons [.zero]) α x (mkApp (.const ``List.nil [.zero]) α),mkApp4 (.const ``Every.one []) α p x proof)

/-- From a proof of `∀ x ∈ m, p x` one about `l`. The kernel computes that both are the same list. -/
def everyOf (α p l m all : Expr) : MetaM Expr := do
  let same := mkExpectedPropHint (← mkEqRefl m) (← mkEq l m)
  return mkAppN (.const ``Every.of []) #[α,p,l,m,same,all]

end Hence.Core
