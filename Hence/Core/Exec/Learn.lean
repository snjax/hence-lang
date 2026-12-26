import Hence.Core.Exec.Tactic

/-! What the specification of a certified callee says about its answer.

The answer is one that the callee's specification gives in some valid state. So the flow of the
called method is followed backwards from its results: every way through it that can return leaves
the conditions on that way and equations for the results. The entries of the callee's tables become
numbers with the bounds that its types and invariants give. No step looks at a contract. -/
namespace Hence.Core.Exec
open Spec

/-- The flow can return these values, whatever other contracts answer on the way. -/
def Gives (vs : List Nat) (f : Flow) : Prop := ∃ calls r, f.Permits calls (.success r) ∧ r.values = vs

section
variable {vs : List Nat}

private theorem Gives.over {f : Flow} (h : Gives vs f) (ends : ∀ q w k, f ≠ .call q w k) : ∃ r, f = .done r ∧ r.values = vs := by
  obtain ⟨calls,r,⟨g,after,rfl⟩,same⟩ := h
  cases calls with
  | nil => exact ⟨r,by cases f <;> cases after <;> rfl,same⟩
  | cons x xs =>
    cases f with
    | call q w k => exact absurd rfl (ends q w k)
    | done | fail | stuck => cases after

theorem Gives.fail {why : Failure} (h : Gives vs (.fail why)) : False := by
  obtain ⟨_,e,_⟩ := h.over nofun; cases e
theorem Gives.stuck (h : Gives vs .stuck) : False := by
  obtain ⟨_,e,_⟩ := h.over nofun; cases e
theorem Gives.ite {q : Prop} [Decidable q] {a b : Flow} (h : Gives vs (if q then a else b)) :
    q ∧ Gives vs a ∨ ¬ q ∧ Gives vs b := by
  by_cases x : q
  · rw [ite_eq_left x] at h; exact .inl ⟨x,h⟩
  · rw [ite_eq_right x] at h; exact .inr ⟨x,h⟩
theorem Gives.named {v : Nat} {k : Nat → Flow} (h : Gives vs (Spec.named v k)) : ∃ x, x = v ∧ Gives vs (k x) := ⟨v,rfl,h⟩
theorem Gives.settle {us : List Nat} {ls : List Log} {c : Commit} (h : Gives vs (Spec.settle us ls c)) : vs = us := by
  cases c with
  | ok t => obtain ⟨r,e,same⟩ := h.over nofun; cases e; exact same.symm
  | fail => exact h.fail.elim
  | stuck => exact h.stuck.elim
theorem Gives.choice {c : Choice} {Q : Nat → Prop} {next : Nat → Flow} (h : Gives vs (Spec.choice c Q next)) :
    ∃ n, Q n ∧ Gives vs (next n) := by
  unfold Spec.choice at h
  split at h
  · next e => exact ⟨_,by have := e.choose_spec; revert this; cases c <;> exact fun x => x.1,h⟩
  · split at h
    · exact h.stuck.elim
    · exact h.fail.elim
theorem Gives.call {q : Request} {w : Option Window} {k : State → Reply → Flow} (h : Gives vs (.call q w k)) :
    ∃ s r, Gives vs (k s r) := by
  obtain ⟨calls,r,⟨g,after,rfl⟩,same⟩ := h
  cases calls with
  | nil => cases after
  | cons x xs =>
    unfold Flow.after at after
    split at after
    · exact ⟨x.state,x.reply,xs,r,⟨_,after,rfl⟩,same⟩
    · cases after
end

/-- What a certified callee guarantees, as a statement about its method. -/
theorem says_gives {P : Package} {t v : Nat} {sig : Signature} {n : String} {p : Core.Spec} {m : Method} (args vs : List Nat)
    (look : P.peers.lookup n = some p) (offers : Abi.offers p sig = true)
    (found : p.methods.find? (·.canonical == sig.canonical) = some m)
    (h : P.says (.call t v sig args (.certified n)) (.returned vs)) (fits : accepts sig.inputs args = true) :
    ∃ s c, Valid p s ∧ Gives vs (m.flow p false s c args) := by
  obtain ⟨s,c,calls,r,valid,permits,same⟩ := h p look offers fits
  refine ⟨s,c,valid,calls,r,?_,same⟩
  unfold Spec.enter at permits
  dsimp only at permits
  rwa [found] at permits

end Hence.Core.Exec

namespace Hence.Core.Verify
open Lean Meta Elab Tactic

/-- A method of a certified callee that this contract calls. -/
structure Learnt where
  callee : String
  signature : Spec.Signature
  /-- The specification of the callee and the constant that stands for it. -/
  spec : Core.Spec
  term : Expr
  /-- `says_gives` for this method, and the normal form of its flow. -/
  fact : Name
  flow : Name

/-- The certified calls of a specification. -/
partial def certified (p : Core.Spec) : List (String × Spec.Signature) :=
  (p.methods ++ p.receive.toList).flatMap (body ·.body) |>.eraseDups
where
  body : Spec.Body → List (String × Spec.Signature)
    | .stop | .ret _ => []
    | .step _ _ (.call _ sig _ _ (.certified n) _ _) rest => (n,sig) :: body rest
    | .step _ _ _ rest => body rest
    | .branch _ _ yes no rest => body yes ++ body no ++ body rest
    | .inline _ _ _ _ inner rest => body inner ++ body rest

/-- Results that say more than that the call succeeded. -/
def Learnt.useful (sig : Spec.Signature) : Bool := sig.outputs.any (·.wire != .ack)

/-- The same hypothesis with a type that is equal by definition. -/
private def retyped (g : MVarId) (h : FVarId) (t : Expr) : MetaM (FVarId × MVarId) := g.withContext do
  let (h',g) ← (← g.assert (← h.getUserName) t (← mkExpectedTypeHint (.fvar h) t)).intro1
  return (h',← g.clear h)

/-- The ways through the flow of the callee that end with these results, as facts. -/
private partial def ways (g : MVarId) (h : FVarId) : TacticM (List MVarId) := do
  let t ← g.withContext do instantiateMVars (← h.getType)
  let f ← g.withContext <| whnfR t.appArg!
  let (h,g) ← retyped g h (.app t.appFn! f)
  let go := fun (rule : Name) (g : MVarId) (h : FVarId) => do
    let (h',g) ← note g (← g.withContext <| mkAppM rule #[.fvar h]) `way
    return (h',← g.clear h)
  if f.isAppOf ``ite then
    let (h,g) ← go ``Exec.Gives.ite g h
    let cases_ ← g.cases h
    let mut out := []
    for c in cases_ do
      let g := c.mvarId
      let h := c.fields[0]!.fvarId!
      let #[only] ← g.cases h | throwError "one way"
      let (test,rest) := (only.fields[0]!.fvarId!,only.fields[1]!)
      let g := only.mvarId
      -- the test may be split, so the rest keeps its own variable
      let some g ← scatter g test `there | continue
      if ← dead? g then continue
      out := out ++ (← ways g rest.fvarId!)
    return out
  else if f.isAppOfArity ``Spec.named 3 && Spec.brief (f.getArg! 1) then
    let (h,g) ← retyped g h (.app t.appFn! ((f.getArg! 2).beta #[f.getArg! 1]))
    ways g h
  else if f.isAppOfArity ``Spec.named 3 || f.isAppOfArity ``Spec.choice 3 then
    let (h,g) ← go (if f.isAppOf ``Spec.named then ``Exec.Gives.named else ``Exec.Gives.choice) g h
    let #[one] ← g.cases h | throwError "one number"
    let #[both] ← one.mvarId.cases one.fields[1]!.fvarId! | throwError "one number"
    let g := both.mvarId
    if f.isAppOf ``Spec.named then return ← ways g both.fields[1]!.fvarId!
    let some (is,g) ← simpFact g both.fields[0]!.fvarId! true lists | return []
    let some g ← scatter g is | return []
    ways g both.fields[1]!.fvarId!
  else if f.isAppOf ``Spec.Flow.call then
    let (h,g) ← go ``Exec.Gives.call g h
    let #[one] ← g.cases h | throwError "one state"
    let #[both] ← one.mvarId.cases one.fields[1]!.fvarId! | throwError "one answer"
    let g := both.mvarId
    let rest := both.fields[1]!.fvarId!
    -- nothing is known about the answers that the callee got
    let (rest,g) ← retyped g rest (← g.withContext do Core.betaReduce (← instantiateMVars (← rest.getType)))
    let values ← g.withContext do
      let hits ← IO.mkRef (#[] : Array Expr)
      (← instantiateMVars (← rest.getType)).forEach fun e => do
        if e.isAppOfArity ``Spec.Reply.nth 2 && !e.hasLooseBVars then
          unless (← hits.get).contains e do hits.modify (·.push e)
      hits.get
    let (σ,_,g) ← g.withContext <| g.generalizeHyp (values.map fun e => {expr := e, xName? := `value}) #[rest]
    ways g (σ.get rest).fvarId!
  else if f.isAppOf ``Spec.settle then
    let (h,g) ← go ``Exec.Gives.settle g h
    let some (h,g) ← simpFact g h true [``List.cons.injEq] | return []
    return (← scatter g h `result).toList
  else if f.isAppOf ``Spec.Flow.fail || f.isAppOf ``Spec.Flow.stuck then
    g.withContext do
      g.assign (← mkFalseElim (← g.getType) (← mkAppM (if f.isAppOf ``Spec.Flow.fail then ``Exec.Gives.fail else ``Exec.Gives.stuck) #[.fvar h]))
    return []
  else g.withContext <| throwError "no normal form of the callee was found here:{indentExpr f}"

/-- Everything that is known about the callee's state becomes facts about numbers. The state
itself and the rest that mentions it are dropped. -/
private def numbersOf (k : Known) (x : Learnt) (g : MVarId) (valid s c : FVarId) : TacticM (Option MVarId) := do
  let peer := {k with spec := x.spec, theory := some x.term, first := false}
  let some (g,_) ← invariants peer g (.fvar valid) (.fvar s) (← mentioned g s) | return none
  let some g ← entries peer g (.fvar valid) | return none
  let (terms,g) ← g.withContext do
    let hits ← IO.mkRef (#[] : Array Expr)
    for d in ← getLCtx do
      if d.isImplementationDetail || d.fvarId == valid then continue
      unless ← isProp d.type do continue
      (← instantiateMVars d.type).forEach fun e => do
        if e.hasLooseBVars then return
        let entry := e.getAppNumArgs == 2 && e.getAppFn == .fvar s
        let field := e.getAppNumArgs == 1 && e.appArg! == .fvar c && [``Spec.Ctx.sender,``Spec.Ctx.self,``Spec.Ctx.value,
          ``Spec.Ctx.balance,``Spec.Ctx.time].any e.isAppOf
        if entry || field then unless (← hits.get).contains e do hits.modify (·.push e)
    return (← hits.get,g)
  let about := fun (g : MVarId) => g.withContext do
    (← getLCtx).foldlM (init := #[]) fun out d => do
      if d.isImplementationDetail then return out
      let t ← instantiateMVars d.type
      return if t.containsFVar s || t.containsFVar c then out.push d.fvarId else out
  -- statements about all keys say nothing about a number
  let mut g := g
  for h in (← about g).reverse do
    if ← g.withContext do
        let t ← instantiateMVars (← h.getType)
        let left := t.replace fun e => if terms.contains e then some (mkNatLit 0) else none
        return left.containsFVar s || left.containsFVar c then
      g ← g.tryClear h
  let (_,_,rest) ← g.withContext <| g.generalizeHyp (terms.map fun e => {expr := e, xName? := `callee}) (← about g)
  let rest ← (← rest.tryClear s).tryClear c
  trace[Hence.core.goal] "a way through the callee:{indentD (MessageData.ofGoal rest)}"
  return some rest

/-- The law of an assumption, as facts about the arguments and the answer. `none` if the answer breaks it. -/
private def lawOf (k : Known) (g : MVarId) (h : FVarId) (n law args vs : Expr) : MetaM (Option MVarId) := g.withContext do
  let laws ← mkAppM ``Package.laws #[k.package]
  let named ← mkDecideProof (← mkAppM ``Membership.mem #[laws,n])
  let (some as,some rs) := (← listLit? args,← listLit? vs) | throwError "the values are no list"
  let fact ← mkExpectedTypeHint (← mkAppM ``Exec.says_law #[named,.fvar h]) <| ← mkEq
    (← mkAppM ``Spec.Expr.eval #[.const ``Spec.State.empty [],.const ``Spec.nobody [],← mkListLit (.const ``Nat []) (as ++ rs),law])
    (← mkAppM ``Option.some #[mkNatLit 1])
  let (h',g) ← note g fact `law
  let some (h',g) ← simpFact (← g.clear h) h' true (lists ++ [``Spec.State.empty]) | return none
  scatter g h' `there

/-- Facts about the answer of a certified callee, in one case for every way through its method,
or the law that an assumption states about an answer.
Without them the proof goes on as for any other contract. -/
def learn (known : List Learnt) (k : Known) (g : MVarId) (h : FVarId) : TacticM (List MVarId) := do
  let without := fun (why : MessageData) => do
    trace[Hence.core] "nothing is learnt from the callee: {why}"
    return [← g.clear h]
  let t ← g.withContext do instantiateMVars (← h.getType)
  let_expr Package.says _ q r := t | return ← without m!"{t}"
  let_expr Spec.Request.call _ _ sig args trust := q | return ← without m!"{q}"
  let_expr Spec.Reply.returned vs := r | return ← without m!"{r}"
  if let (``Spec.Trust.assumed,#[n,law]) := trust.getAppFnArgs then
    let saved ← saveState
    try return (← lawOf k g h n law args vs).toList catch e => saved.restore; return ← without e.toMessageData
  let_expr Spec.Trust.certified n := trust | return ← without m!"{trust}"
  let .lit (.strVal n) := n | return ← without m!"{n}"
  let saved ← saveState
  try
    let some x ← g.withContext <| known.findM? fun x => do
        if x.callee != n then return false else withReducible <| isDefEq sig (toExpr x.signature)
      | without m!"no guarantee of {n}"
    g.withContext do
    let some as ← listLit? args | throwError "the arguments are no list"
    let fact ← mkAppM x.fact #[args,vs,.fvar h]
    let .forallE _ fits _ _ ← whnfR (← inferType fact) | throwError "the fact has another form"
    let sure ← mkFreshExprSyntheticOpaqueMVar fits
    for g in ← compute sure.mvarId! [``Spec.accepts,``Spec.Slot.accepts,``Spec.Wire.carries,``Spec.Ty.has,``Spec.Ty.bound,``Spec.flat] do
      for g in ← pieces g do unless ← linear g do throwError "the arguments may be out of range"
    let (h',g) ← note g (.app fact (← instantiateMVars sure)) `callee
    let g ← g.clear h
    let #[a] ← g.cases h' | throwError "one state"
    let #[b] ← a.mvarId.cases a.fields[1]!.fvarId! | throwError "one context"
    let #[d] ← b.mvarId.cases b.fields[1]!.fvarId! | throwError "one flow"
    let (s,c,valid,gives) := (a.fields[0]!.fvarId!,b.fields[0]!.fvarId!,d.fields[0]!.fvarId!,d.fields[1]!.fvarId!)
    let g := d.mvarId
    -- the cases of the method, with these arguments
    let (gives,g) ← g.withContext do
      let same := mkAppN (.const x.flow []) (#[.fvar s,.fvar c] ++ as.toArray)
      let some (_,_,normal) := (← inferType same).eq? | throwError "no normal form"
      let t ← instantiateMVars (← gives.getType)
      let (h,g) ← (← g.assert `gives (.app t.appFn! normal) (← mkEqMP (← mkCongrArg t.appFn! same) (.fvar gives))).intro1
      return (h,← g.clear gives)
    (← ways g gives).filterMapM fun g => numbersOf k x g valid s c
  catch e =>
    saved.restore
    without e.toMessageData

end Hence.Core.Verify
