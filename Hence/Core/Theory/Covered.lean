import Hence.Core.Theory.Balances

/-!
What a contract owes is covered by its balance at a token. Others may send it tokens at any time, so its balance is no exact quantity:
their calls never lower it, and what the contract asks for changes it by what the requests say.
-/
namespace Hence.Core.Spec

/-- What `k` itself gets when it calls a token with this name and these arguments, less what it pays. An answer `false` moves nothing. -/
def earned (k : Address) (method : String) (args : List Nat) (r : Reply) : Int :=
  if r.confirms then match method, args with
    | "transfer", [to,n] => if to = k then 0 else -n
    | "transferFrom", [a,b,n] => (if b = k then (n : Int) else 0) - if a = k then n else 0
    | _, _ => 0
  else 0

/-- What the contract `me` gets by a request at `token`, less what it pays there. -/
def Request.gets (me token : Address) : Request × Reply → Int
  | (.call a _ sig args _,r) => if a = token then earned me sig.name args r else 0
  | _ => 0

theorem Request.gets_earned {me token : Address} {q : Request} (to : q.to = some token) (named : q.Named) (r : Reply) :
    Request.gets me token (q,r) = earned me q.method q.args r := by
  cases q <;> simp_all [Request.gets,Request.to,Request.Named,Request.method,Request.args,earned]

theorem Request.gets_other {me token : Address} {q : Request} (to : q.to ≠ some token) (r : Reply) : Request.gets me token (q,r) = 0 := by
  cases q <;> simp_all [Request.gets,Request.to]

/-- The balance of `k` at a token as far as only `k` itself can lower it. `safe` is what this needs, such as that `k` has allowed nobody
    to take anything. `used` are the methods that `k` calls. -/
def Guards (p : Core.Spec) [M : Model p] (balance : M.State → Address → Nat) (safe : M.State → Address → Prop) (used : List String) : Prop :=
  ∀ a c m args xs b vs, M.Valid a → M.Valid b → M.Answers a c m args xs b vs → ∀ k, safe a k →
    (c.sender ≠ k → safe b k ∧ balance a k ≤ balance b k) ∧
    (c.sender = k → m ∈ used → safe b k ∧ (balance a k : Int) + earned k m args (.returned vs) ≤ balance b k)

variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} {busy : List ι} {s t : ι → State} {cs : List (ι × Call)}
  [M : ∀ i, Model (p i)]

omit [DecidableEq ι] in
private theorem guarded {j : ι} {k : Nat} {balance : (M j).State → Address → Nat} {safe : (M j).State → Address → Prop} {used : List String}
    (law : Guards (p j) balance safe used) {s t : State} {cs : List Call} (run : Run (p j) (me j) s cs t) (valid : Valid (p j) s) (start : safe ((M j).view s) k) :
    ∀ xs : List Act, (∀ x ∈ xs, x.request.method ∈ used ∧ x.request.Named) → xs.length = (cs.filter (·.ctx.sender = k)).length →
      (∀ q ∈ xs.zip (cs.filter (·.ctx.sender = k)), q.1.IsCall q.2) → (∀ x ∈ xs, x.request.to = some (me j)) →
      safe ((M j).view t) k ∧ (balance ((M j).view s) k : Int) + (xs.map fun x => Request.gets k (me j) x.said).sum ≤ balance ((M j).view t) k := by
  induction run with
  | nil => intro xs _ len _ _; cases xs with | nil => exact ⟨start,by simp⟩ | cons => cases len
  | @cons s t c cs fits rest ih =>
    have ⟨after,_⟩ := fits.step valid
    have ans := fits.answers valid
    have ⟨free,mine⟩ := law _ _ _ _ _ _ _ ((M j).valid valid) ((M j).valid after) ans k start
    intro xs asks len calls to
    by_cases e : c.ctx.sender = k
    · simp only [List.filter_cons,e,decide_true,ite_true] at len calls
      cases xs with
      | nil => cases len
      | cons x xs =>
        have call := calls (x,c) (by simp)
        have name : c.method = x.request.method := by rw [← Request.input_name,call.input]
        have args : c.input.args = x.request.args := by rw [← call.input]; cases x.request <;> rfl
        have ⟨known,named⟩ := asks x List.mem_cons_self
        have ⟨safe',one⟩ := mine e (name ▸ known)
        have ⟨last,more⟩ := ih after safe' xs (fun y m => asks y (List.mem_cons_of_mem _ m)) (by simpa using len)
          (fun q m => calls q (by simp [m])) (fun y m => to y (List.mem_cons_of_mem _ m))
        refine ⟨last,?_⟩
        rw [name,args] at one
        have same : Request.gets k (me j) x.said = earned k x.request.method x.request.args (.returned c.result.values) := by
          rw [Act.said,call.answer,Request.gets_earned (to x List.mem_cons_self) named]
        simp only [List.map_cons,List.sum_cons,same]
        omega
    · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,ite_false] at len calls
      have ⟨safe',up⟩ := free e
      have ⟨last,more⟩ := ih after safe' xs asks len calls to
      exact ⟨last,by omega⟩

/-- `owes` of the contract `i` stays covered by its balance at `j`, if no call of `i` raises it by more than its requests bring in. -/
theorem Turns.covered {i j : ι} (ne : i ≠ j) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {balance : (M j).State → Address → Nat}
    {safe : (M j).State → Address → Prop} {used : List String} (law : Guards (p j) balance safe used) {J : (M i).State → Prop} {owes : (M i).State → Int}
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → c.self = me i → c.sender ≠ me i → J a →
      J b ∧ (∀ x ∈ xs, x.request.to = some (me j) → x.request.method ∈ used ∧ x.request.Named) ∧
      owes b ≤ owes a + (xs.map fun x => Request.gets (me i) (me j) (x.request,x.reply)).sum)
    (h : Turns p me them busy s cs t) (free : i ∉ busy) (vi : Valid (p i) (s i)) (vj : Valid (p j) (s j)) (start : safe ((M j).view (s j)) (me i))
    (known : J ((M i).view (s i))) (first : owes ((M i).view (s i)) ≤ balance ((M j).view (s j)) (me i)) :
    safe ((M j).view (t j)) (me i) ∧ J ((M i).view (t i)) ∧ owes ((M i).view (t i)) ≤ balance ((M j).view (t j)) (me i) := by
  induction h with
  | nil => exact ⟨start,known,first⟩
  | @cons busy s t u inner rest k c notBusy fits caller meanwhile _ matched _ ih ih' =>
    by_cases e : k = i
    · subst e
      have ⟨after,step⟩ := fits.step vi
      have own := meanwhile.own
      have ⟨len,calls⟩ := pairs_of (j := j) inj matched.1 matched.2 (fun d m => own d (List.mem_filter.mp m).1)
      have pre : (c.acts.filter fun x => x.request.to.any (them.contains ·)).filter (·.request.to = some (me j)) = c.acts.filter (·.request.to = some (me j)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases e : x.request.to = some (me j)
        · simp only [e,decide_true,Bool.true_and]; simpa using mine j
        · simp [e]
      have post : ∀ ds : List (ι × Call), only j (ds.filter fun d => d.2.ctx.sender = me k) = (only j ds).filter (·.ctx.sender = me k) := by
        intro ds
        induction ds with
        | nil => rfl
        | cons d ds ih => by_cases a : d.1 = j <;> by_cases b : d.2.ctx.sender = me k <;> simp_all [only]
      rw [pre,post] at len calls
      have other : c.ctx.sender ≠ me k := fun x => by
        obtain ⟨l,m,y⟩ := caller (x ▸ mine k)
        have := inj _ _ (x.symm.trans y)
        subst this
        cases busy with
        | nil => cases m
        | cons b bs => cases m; exact free List.mem_cons_self
      have ⟨known',asked,pays⟩ := asks _ _ _ _ _ ((M k).valid vi) ((M k).valid after) step fits.self other known
      have to : ∀ x ∈ c.acts.filter (·.request.to = some (me j)), x.request.to = some (me j) := fun x m => of_decide_eq_true (List.mem_filter.mp m).2
      have ⟨safe',one⟩ := guarded law (meanwhile.run j) vj start _
        (fun x m => asked (x.seen (M k).view) (List.mem_map.mpr ⟨x,(List.mem_filter.mp m).1,rfl⟩) (to x m)) len calls to
      have skip : ∀ xs : List Act, ((xs.filter (·.request.to = some (me j))).map fun x => Request.gets (me k) (me j) x.said).sum =
          (xs.map fun x => Request.gets (me k) (me j) x.said).sum := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          by_cases e : x.request.to = some (me j)
          · simp only [List.filter_cons,e,decide_true,ite_true,List.map_cons,List.sum_cons,ih]
          · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih,Act.said,Request.gets_other e,Int.zero_add]
      rw [skip] at one
      have same : ((c.acts.map (Act.seen (M k).view)).map fun x => Request.gets (me k) (me j) (x.request,x.reply)) = c.acts.map fun x => Request.gets (me k) (me j) x.said := by
        rw [List.map_map]; rfl
      rw [same] at pays
      have nj : ¬ j = k := Ne.symm ne
      have go := ih' free
      simp only [ite_true,nj,ite_false] at go
      exact go after ((meanwhile.run j).history (M := M j) vj).1 safe' known' (by omega)
    · have ni : ¬ i = k := Ne.symm e
      have ⟨safe1,known1,first1⟩ := ih (by simp [ni,free]) vi vj start known first
      have vi1 := ((meanwhile.run i).history (M := M i) vi).1
      have vj1 := ((meanwhile.run j).history (M := M j) vj).1
      have go := ih' free
      by_cases f : k = j
      · subst f
        have quiet := (meanwhile.waits k List.mem_cons_self).1
        have other : c.ctx.sender ≠ me i := fun x => by
          obtain ⟨l,m,y⟩ := caller (x ▸ mine i)
          have := inj _ _ (x.symm.trans y)
          subst this
          cases busy with
          | nil => cases m
          | cons b bs => cases m; exact free List.mem_cons_self
        have ⟨after,_⟩ := fits.step vj
        have ⟨safe2,up⟩ := (law _ _ _ _ _ _ _ ((M k).valid vj) ((M k).valid after) (fits.answers vj) (me i) start).1 other
        rw [quiet] at first1
        simp only [ni,ite_true,ite_false] at go
        exact go vi1 after safe2 known1 (by omega)
      · have nj : ¬ j = k := Ne.symm f
        simp only [ni,nj,ite_false] at go
        exact go vi1 vj1 safe1 known1 first1

namespace Together
variable [Family p]

/-- **What the contract `i` owes is covered by its balance at the token `j`, in every history of the two and all others with them.** It
    speaks of the moments between two calls from outside. `J` is what the contract knows of its tokens. -/
theorem covered (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {safe : (M j).State → Address → Prop} {used : List String}
    (law : Guards (p j) balance safe used) {J : (M i).State → Prop} {owes : (M i).State → Int}
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → c.self = h.me i → c.sender ≠ h.me i → J a →
      J b ∧ (∀ x ∈ xs, x.request.to = some (h.me j) → x.request.method ∈ used ∧ x.request.Named) ∧
      owes b ≤ owes a + (xs.map fun x => Request.gets (h.me i) (h.me j) (x.request,x.reply)).sum)
    (start : safe (h.life j).start (h.me i)) (known : J (h.life i).start) (first : owes (h.life i).start ≤ balance (h.life j).start (h.me i)) :
    owes (h.life i).now ≤ balance (h.life j).now (h.me i) :=
  (h.turns.covered ne (fun _ _ => h.me_inj) h.mem_family law asks nofun ((h.life i).birth (M := M i)).1 ((h.life j).birth (M := M j)).1 start known first).2.2

end Together

end Hence.Core.Spec

namespace Hence.Core.Theory
open Lean Meta Elab Tactic

/-- Drops that a state is the only one with some properties. It costs time and says nothing about a balance. -/
elab "drop_only" : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let .forallE _ t b _ := (← instantiateMVars d.type).consumeMData | continue
    if b.hasLooseBVars && (t.getAppFn.constName?.any fun n => n.getString! == "State") then g ← g.tryClear d.fvarId
  return g

/-- Proves `Guards` for the specification of a token: only the owner lowers a balance. -/
elab "guards_law" : tactic => withMainContext do
  let root ← importOf (← instantiateMVars (← getMainTarget))
  let id := mkIdent root
  evalTactic (← `(tactic| (
    intro a c m args xs b vs $(mkIdent `validA) $(mkIdent `validB) s k safe
    each_step s)))
  let mut says := #[]
  let mut told := []
  for way in ← getGoals do
    let name := match ← way.getTag with | .str _ m => m | _ => "a call"
    unless ← closes way (← `(tactic| (
        open_step $(mkIdent `validA) of $id
        open_step $(mkIdent `validB) of $id
        refine ⟨fun other => ?_, fun mine known => ?_⟩
        all_goals
          open_ways
          all_goals
            drop_only
            note_receivers
            simp [Spec.earned, Spec.Reply.confirms] at *
          all_goals first | done | omega | (simp_all; done) | grind | (simp_all; omega)))) do
      if told.contains name then continue
      told := name :: told
      says := says.push m!"{name}: could not show that only the owner lowers a balance"
  unless says.isEmpty do throwError "not proved for this token\n{failed says}"
  setGoals []

/-- A case for each value of a number that a source declares with a few values, such as the coins of a pool. -/
elab "split_small" : tactic => do
  let rec go (g : MVarId) : Nat → TacticM (List MVarId)
    | 0 => return [g]
    | fuel+1 => g.withContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let (``LT.lt,#[_,_,x,n]) := (← instantiateMVars d.type).getAppFnArgs | continue
        let some n := n.nat? | continue
        unless x.isFVar && 1 < n && n ≤ 8 do continue
        let is := (List.range n).toArray.map fun k => Syntax.mkNumLit (toString k)
        let v := mkIdent `v
        let h ← Term.exprToSyntax d.toExpr
        let any ← is.pop.foldrM (fun k t => `($v = $k ∨ $t)) (← `($v = $(is.back!)))
        let small := mkIdent `small
        let one ← withLCtx {} {} <| Term.elabTermAndSynthesize (← `(fun ($v : Nat) (_ : $v < $(quote n)) => (by omega : $any))) none
        let one ← Term.exprToSyntax one
        let x ← Term.exprToSyntax x
        let gs ← Tactic.run g do evalTactic (← `(tactic| (
          have $small := $one $x $h
          repeat' (refine Or.elim $small ?_ ?_ <;> intro $small:ident)
          all_goals subst $small)))
        return (← gs.mapM (go · fuel)).flatten
      return [g]
  setGoals ((← (← getGoals).mapM (go · 6)).flatten)
/-- Writes the new state in the goal out with what the step says about each field. -/
elab "write_out" x:ident : tactic => withMainContext do
  let b ← getFVarId x
  let mut out : Array (TSyntax `term) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ok ← forallTelescope (← instantiateMVars d.type) fun _ t => do
      let some (_,l,r) := t.eq? | return false
      return l.getAppArgs.any (·.isFVarOf b) && !(r.containsFVar b)
    if ok then out := out.push (← Term.exprToSyntax d.toExpr)
  evalTactic (← `(tactic| simp only [$[$out:term],*]))
/-- Forgets all other facts. -/
elab "keep_only" x:ident : tactic => liftMetaTactic1 fun g => g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail || d.userName == x.getId then continue
    if ← isProp d.type then g ← g.tryClear d.fvarId
  return g
/-- Keeps the plain facts about numbers that do not speak of the new state `x`. -/
elab "keep_plain" x:ident : tactic => liftMetaTactic1 fun g => g.withContext do
  let b := (← getLocalDeclFromUserName x.getId).fvarId
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    let plain := match t.consumeMData.getAppFn with
      | .const n _ => [``Eq,``LE.le,``LT.lt,``Not,``Ne,``And].contains n
      | _ => false
    if t.containsFVar b || !plain then g ← g.tryClear d.fvarId
  return g

/-- Proves for the contract that no call raises what it owes by more than its requests bring in. `known` is what it knows of its tokens,
which it never changes: equations and inequations between addresses. -/
elab "covers_law" : tactic => withMainContext do
  let limit := (← readThe Core.Context).maxHeartbeats
  let known := mkIdent `known; let b := mkIdent `b; let apart := mkIdent `apart
  withTheReader Core.Context ({· with maxHeartbeats := 0}) do
    evalTactic (← `(tactic| (
      intro a c m xs $b _ _ s $(mkIdent `own) $(mkIdent `other) $known
      each_step s)))
    -- The claim is given by functions of the state.
    setGoals (← (← getGoals).mapM fun g => g.withContext do
      let some d := (← getLCtx).findFromUserName? `known | return g
      let g ← g.replaceLocalDeclDefEq d.fvarId (← Core.betaReduce (← instantiateMVars d.type))
      g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType))))
    let mut says := #[]
    let mut told := []
    for way in ← getGoals do
      let name := match ← way.getTag with | .str _ m => m | _ => "a call"
      let ok ← withTheReader Core.Context ({· with maxHeartbeats := limit}) <| tryCatchRuntimeEx (closes way (← `(tactic| (
        refine ⟨?_,?_,?_⟩
        · write_out $b; exact $known
        · have $apart := $known
          keep_only $apart
          simp [plain_name, Spec.Request.to, Spec.Request.method, Spec.Request.Named, $apart:ident]
        · write_out $b
          have $apart := $known
          keep_plain $b
          split_small
          all_goals simp [Spec.Request.gets, Spec.earned, Spec.Reply.confirms, $apart:ident, $(mkIdent `own):ident, $(mkIdent `other):ident] at *
          all_goals omega)))) fun _ => return false
      if ok || told.contains name then continue
      told := name :: told
      says := says.push m!"{name}: could not show that it brings in what it adds to the debt"
    unless says.isEmpty do throwError "not shown\n{failed says}"
    setGoals []

end Hence.Core.Theory
