import Hence.Core.Theory.Counted
import Hence.Core.Theory.Import
/-! ### What a group has at a token whose source is known -/
namespace Hence.Core.Spec

/-- A token whose source says who has how much. `balance` is what its `balanceOf` answers, and it is the engine that proves this. -/
class HasBalances (p : Core.Spec) [M : Model p] where
  balance : M.State → Address → Nat
  /-- Without this method the next line would say nothing. -/
  declared : p.methods.any (·.canonical == "balanceOf(address)") = true
  answers : ∀ a c args xs b vs, M.Valid a → M.Valid b → M.Answers a c "balanceOf" args xs b vs → ∀ k, args = [k] → vs = [balance a k]
end Hence.Core.Spec
namespace Hence.Core.Spec
attribute [implicit_reducible] HasBalances.balance
namespace Together
variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} [M : ∀ i, Model (p i)] [Family p]

/-- What the group has at the token `j` now. The contracts of the history are not in the group. -/
def balances (h : Together p) (G : Group) (j : ι) [T : HasBalances (p j)] : Nat := holding (h.outside G).eraseDups (T.balance (h.life j).now)
/-- How much more the group has at the token `j` than at its creation. It compares balances, so also counts what is minted, burnt or
    sent to somebody directly. -/
def balanceChange (h : Together p) (G : Group) (j : ι) [T : HasBalances (p j)] : Int :=
  (h.balances G j : Int) - holding (h.outside G).eraseDups (T.balance (h.life j).start)
/-- The same since an earlier moment of the history. -/
def balanceChangeSince (g h : Together p) (G : Group) (j : ι) [HasBalances (p j)] : Int := (g.balances G j : Int) - h.balances G j

theorem start_eq {h g : Together p} (le : h ≤ g) (j : ι) : (h.life j).start = (g.life j).start := by
  obtain ⟨e,_⟩ := le
  show (M j).view ((h.birth j).1.first.state) = (M j).view ((g.birth j).1.first.state)
  rw [e]
omit M in
theorem outside_eq {h g : Together p} (le : h ≤ g) (G : Group) : h.outside G = g.outside G := by
  obtain ⟨e,_⟩ := le
  have : h.me = g.me := funext fun i => by show (h.birth i).1.me = (g.birth i).1.me; rw [e]
  simp only [Together.outside,Together.family,this]

theorem balanceChange_since {h g : Together p} (le : h ≤ g) (G : Group) (j : ι) [HasBalances (p j)] :
    g.balanceChangeSince h G j = g.balanceChange G j - h.balanceChange G j := by
  simp only [balanceChangeSince,balanceChange,start_eq le,outside_eq le]; omega
/-- **Where nobody but the contract `i` calls the token, its `gain` is the change of the balances.** -/
theorem gain_is_balanceChange (h : Together p) {i j : ι} (ne : i ≠ j) [T : HasBalances (p j)] {used : List String} (law : Transfers (p j) T.balance used)
    (some_ : h.me j ≠ Spec.ether) (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → ∀ x ∈ xs, x.request.to = some (h.me j) →
      x.request.method ∈ used ∧ x.request.Named) (G : Group) (only_ : ∀ c ∈ (h.life j).calls, c.ctx.sender = h.me i) (agree : hearsAll (p i) (p j) = true := by hears) :
    (h.life i).gain (h.outside G) (h.me j) = h.balanceChange G j := by
  have same : (h.life i).outside (h.outside G) = h.outside G := by
    refine List.filter_eq_self.mpr fun a m => ?_
    have := (List.mem_filter.mp m).2
    exact decide_eq_true fun e => (of_decide_eq_true this) (e ▸ h.mem_family i)
  have all := h.gain_is_all ne law some_ asks (h.outside G) only_ agree
  rw [same] at all
  unfold balanceChange balances; omega
end Together
end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic Command

/-- Proves that `balanceOf` answers with this balance. -/
elab "answers_law" : tactic => withGoals <| withMainContext do
  let root ← importOf (← instantiateMVars (← getMainTarget))
  let id := mkIdent root
  evalTactic (← `(tactic| (
    intro a c args xs b vs $(mkIdent `validA) $(mkIdent `validB) s k one
    subst one
    each_step s)))
  for way in ← getGoals do
    unless ← closes way (← `(tactic| (
        try open_step $(mkIdent `validA) of $id
        open_ways
        all_goals first | done | (simp at *; done) | (simp_all; done) | grind))) do throwError "balanceOf: could not show that it answers with this balance"
  setGoals []

/-- Finds the field that `balanceOf` answers with, if there is one. -/
def findBalance (x : Name) : CommandElabM Bool := do
  let env ← getEnv
  let state := x ++ `State
  let some info := getStructureInfo? env state | return false
  for f in info.fieldNames do
    let found ← liftTermElabM do
      let t ← instantiateMVars (← inferType (.const (state ++ f) []))
      forallTelescope t fun xs r => return xs.size == 2 && r.isConstOf ``Nat
    unless found do continue
    let before ← get
    let spec := mkIdent (x ++ `spec)
    elabCommand (← `(instance $(mkIdent (x ++ `balances)):ident : Hence.Core.Spec.HasBalances $spec := ⟨$(mkIdent (state ++ f)),by native_decide,by answers_law⟩))
    if (← get).messages.hasErrors then set before else return true
  return false

syntax togetherRow := ident " : " ident
/-- `hence_together Both with pool : Pool, lp : LP` for two imports. For `h : Both` then `h.pool` is a life of `Pool` and `h.lp` one of
    `LP`, and `.pool` and `.lp` are their names in `h.calls`. -/
syntax (name := togetherCommand) "hence_together " ident " with " togetherRow,+ : command

/-- All that the command makes. Each name of it begins with that of the history, and `Audit.lean` knows the form of each. -/
def makeTogether (name : Ident) (rows : Array (Ident × Ident)) : CommandElabM Unit := do
  let part (x : Ident) (n : Name) := mkIdentFrom x (x.getId ++ n)
  for (n,x) in rows do
    if ["Who","specs","family","models"].contains n.getId.toString then throwErrorAt n "{n.getId} is a word for the whole history. Choose another name"
    if (← getEnv).contains (``Spec.Together ++ n.getId) then
      throwErrorAt n "{n.getId} is a word for the whole history. Choose another name"
    discard <| liftCoreM <| realizeGlobalConstNoOverloadWithInfo (part x `spec)
  let who := part name `Who
  let specs := part name `specs
  let names := rows.map (·.1)
  let keys := names.map fun n => mkIdentFrom n (who.getId ++ n.getId)
  let field (n : Name) := rows.map fun (_,x) => part x n
  let (spec,model) := (field `spec,field `model)
  elabCommand (← `(inductive $who where $[| $names:ident]* deriving DecidableEq))
  elabCommand (← `(abbrev $specs : $who → Hence.Core.Spec := fun i => match i with $[| $keys => $spec]*))
  elabCommand (← `(instance $(part name `isFamily):ident : Spec.Family $specs where
    members := [$keys,*]
    complete := by intro i; cases i <;> simp
    once := by decide))
  elabCommand (← `(instance $(part name `models):ident : ∀ i, Spec.Model ($specs i) := fun i => match i with $[| $keys => $model]*))
  elabCommand (← `(abbrev $name := Spec.Together $specs))
  let h := mkIdent `h
  for ((n,x),k) in rows.zip keys do
    elabCommand (← `(abbrev $(part name n.getId) ($h : $name) : Spec.Life $(part x `spec) := Spec.Together.life $h $k))

@[command_elab togetherCommand] def elabTogether : CommandElab := fun stx => do
  let `(hence_together $name:ident with $rows,*) := stx | throwUnsupportedSyntax
  let rows ← rows.getElems.mapM fun
    | `(togetherRow| $n:ident : $x:ident) => pure (n,x)
    | _ => throwUnsupportedSyntax
  makeTogether name rows
  -- What `h.balanceChange` compares. Two histories can have the same token.
  for (_,x) in rows do
    let s ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom x (x.getId ++ `spec))
    let known ← liftTermElabM do
      let p ← Term.elabTerm (mkIdent s) none
      return (← synthInstance? (← mkAppOptM ``Spec.HasBalances #[p,none])).isSome
    unless known do discard <| findBalance s.getPrefix

end Hence.Core.Theory
