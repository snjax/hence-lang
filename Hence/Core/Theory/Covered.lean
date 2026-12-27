import Hence.Core.Theory.Balances

/-!
What a contract owes is covered by its balance at a token. Others may send it tokens at any time, so its balance is no exact quantity:
their calls never lower it, and what the contract asks for changes it by what the requests say. If the contract asks for its balance, the
answer is the balance at that moment. So a contract can pay out whatever it holds above its debts.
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

/-- How the balance of `me` at `token` goes from `n` to `m` while these requests are answered. In between others can raise it, and
    `balanceOf` answers with what it is at that moment. -/
def Ledger (me token : Address) : List (Request × Reply) → Nat → Nat → Prop
  | [], n, m => n ≤ m
  | (q,r) :: xs, n, m => if q.to = some token
      then ∃ k l : Nat, n ≤ k ∧ (q.method = "balanceOf" → q.args = [me] → r = .returned [k]) ∧ (k : Int) + earned me q.method q.args r ≤ l ∧ Ledger me token xs l m
      else Ledger me token xs n m

theorem Ledger.lower {me token : Address} : ∀ {xs : List (Request × Reply)} {n n' m : Nat}, n' ≤ n → Ledger me token xs n m → Ledger me token xs n' m
  | [], _, _, _, le, h => Nat.le_trans le h
  | (q,r) :: xs, n, n', m, le, h => by
    unfold Ledger at h ⊢
    split at h
    · next e =>
      obtain ⟨k,l,a,b⟩ := h
      rw [ite_eq_left e]
      exact ⟨k,l,Nat.le_trans le a,b⟩
    · next e => rw [ite_eq_right e]; exact h.lower le

theorem Request.gets_other {me token : Address} {q : Request} (to : q.to ≠ some token) (r : Reply) : Request.gets me token (q,r) = 0 := by
  cases q <;> simp_all [Request.gets,Request.to]

/-- The balance of `k` at a token as far as only `k` itself can lower it. `safe` is what this needs, such as that `k` has allowed nobody
    to take anything. `used` are the methods that `k` calls. -/
def Guards (p : Core.Spec) [M : Model p] (balance : M.State → Address → Nat) (safe : M.State → Address → Prop) (used : List String) : Prop :=
  ∀ a c m args xs b vs, M.Valid a → M.Valid b → M.Answers a c m args xs b vs → ∀ k, safe a k →
    (c.sender ≠ k → safe b k ∧ balance a k ≤ balance b k) ∧
    (c.sender = k → m ∈ used → safe b k ∧ (m = "balanceOf" → args = [k] → vs = [balance a k]) ∧ (balance a k : Int) + earned k m args (.returned vs) ≤ balance b k)

/-- For a contract that does not ask for its balance it is enough what the requests bring in together. -/
theorem Ledger.sum {me token : Address} : ∀ {xs : List (Request × Reply)} {n m : Nat}, (∀ x ∈ xs, x.1.to = some token → x.1.Named) → Ledger me token xs n m →
    (n : Int) + (xs.map (Request.gets me token)).sum ≤ m
  | [], _, _, _, h => by simpa using Int.ofNat_le.mpr h
  | (q,r) :: xs, n, m, named, h => by
    unfold Ledger at h
    have rest := fun y (m : y ∈ xs) => named y (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.sum_cons]
    split at h
    · next e =>
      obtain ⟨k,l,a,_,b,c⟩ := h
      have := c.sum rest
      rw [Request.gets_earned e (named _ List.mem_cons_self e)]; omega
    · next e => have := h.sum rest; rw [Request.gets_other e]; omega

variable {ι : Type} [DecidableEq ι] {p : ι → Core.Spec} {me : ι → Nat} {them : List Nat} {busy : List ι} {s t : ι → State} {cs ls : List (ι × Call)}
  [M : ∀ i, Model (p i)]

omit [DecidableEq ι] in
private theorem guarded {j : ι} {k : Nat} {balance : (M j).State → Address → Nat} {safe : (M j).State → Address → Prop} {used : List String}
    (law : Guards (p j) balance safe used) {xs : List Act} {s t : State} {cs : List Call} (run : Worked (p j) (me j) k xs s cs t) (valid : Valid (p j) s)
    (start : safe ((M j).view s) k) (asks : ∀ x ∈ xs, x.request.method ∈ used ∧ x.request.Named) :
      safe ((M j).view t) k ∧ Ledger k (me j) (xs.map Act.said) (balance ((M j).view s) k) (balance ((M j).view t) k) := by
  induction run with
  | nil => exact ⟨start,Nat.le_refl _⟩
  | @other xs s t c cs fits free _ ih =>
    have ⟨after,_⟩ := fits.step valid
    have ⟨safe',up⟩ : safe ((M j).view c.result.state) k ∧ balance ((M j).view s) k ≤ balance ((M j).view c.result.state) k := free.elim
      (law _ _ _ _ _ _ _ ((M j).valid valid) ((M j).valid after) (fits.answers valid) k start).1 fun e => by rw [e]; exact ⟨start,Nat.le_refl _⟩
    have ⟨last,more⟩ := ih after safe' asks
    exact ⟨last,more.lower up⟩
  | @asked x xs s t c cs to fits e call _ ih =>
    have ⟨after,_⟩ := fits.step valid
    have ans := fits.answers valid
    have ⟨_,mine⟩ := law _ _ _ _ _ _ _ ((M j).valid valid) ((M j).valid after) ans k start
    have name : c.method = x.request.method := by rw [← Request.input_name,call.input]
    have args : c.input.args = x.request.args := by rw [← call.input]; cases x.request <;> rfl
    have ⟨known,_⟩ := asks x List.mem_cons_self
    have ⟨safe',told,one⟩ := mine e (name ▸ known)
    have ⟨last,more⟩ := ih after safe' fun y m => asks y (List.mem_cons_of_mem _ m)
    refine ⟨last,?_⟩
    rw [name,args] at one told
    have said : x.said = (x.request,.returned c.result.values) := by rw [Act.said,call.answer]
    rw [List.map_cons,said]
    unfold Ledger
    rw [ite_eq_left to]
    exact ⟨_,_,Nat.le_refl _,fun a b => congrArg Reply.returned (told a b),one,more⟩

/-- `Backed` relates the state of the contract `i` to its balance at `j`, and a higher balance is never worse. It stays true, if every call of
    `i` keeps it while its requests are answered. It can say something about each finite group of users, which no single number does. -/
theorem Turns.backed {i j : ι} (ne : i ≠ j) (agree : hearsAll (p i) (p j) = true) (inj : ∀ i j, me i = me j → i = j) (mine : ∀ i, me i ∈ them) {balance : (M j).State → Address → Nat}
    {safe : (M j).State → Address → Prop} {used : List String} (law : Guards (p j) balance safe used) {J : (M i).State → Prop} {Backed : (M i).State → Nat → Prop}
    (more : ∀ a n m, n ≤ m → Backed a n → Backed a m)
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → Called (me i) c xs → J a →
      J b ∧ (∀ x ∈ xs, x.request.to = some (me j) → x.request.method ∈ used ∧ x.request.Named) ∧
      ∀ n m, Ledger (me i) (me j) (xs.map fun x => (x.request,x.reply)) n m → Backed a n → Backed b m)
    (h : Turns p me them busy s cs ls t) (free : i ∉ busy) (vi : Valid (p i) (s i)) (vj : Valid (p j) (s j)) (start : safe ((M j).view (s j)) (me i))
    (known : J ((M i).view (s i))) (first : Backed ((M i).view (s i)) (balance ((M j).view (s j)) (me i))) :
    safe ((M j).view (t j)) (me i) ∧ J ((M i).view (t i)) ∧ Backed ((M i).view (t i)) (balance ((M j).view (t j)) (me i)) := by
  induction h with
  | nil => exact ⟨start,known,first⟩
  | @cons busy s t u inner _ rest _ k c _ fits alone caller meanwhile _ matched _ ih ih' =>
    by_cases e : k = i
    · subst e
      have ⟨after,step⟩ := fits.step vi
      have other : c.ctx.sender ≠ me k := fun x => by
        obtain ⟨l,m,y⟩ := caller (x ▸ mine k)
        have := inj _ _ (x.symm.trans y)
        subst this
        cases busy with
        | nil => cases m
        | cons b bs => cases m; exact free List.mem_cons_self
      have ⟨known',asked,pays⟩ := asks _ _ _ _ _ ((M k).valid vi) ((M k).valid after) step ⟨fits.real,fits.self,other,fits.windows alone⟩ known
      have to : ∀ x ∈ c.acts.filter (·.request.to = some (me j)), x.request.to = some (me j) := fun x m => of_decide_eq_true (List.mem_filter.mp m).2
      have ⟨safe',one⟩ := guarded law (meanwhile.heard agree inj mine fits matched) vj start
        (fun x m => asked (x.seen (M k).view) (List.mem_map.mpr ⟨x,(List.mem_filter.mp m).1,rfl⟩) (to x m))
      have skip : ∀ (xs : List Act) (n m : Nat), Ledger (me k) (me j) ((xs.filter (·.request.to = some (me j))).map Act.said) n m →
          Ledger (me k) (me j) (xs.map Act.said) n m := by
        intro xs
        induction xs with
        | nil => exact fun _ _ h => h
        | cons x xs ih =>
          intro n m h
          rw [List.map_cons,Act.said]
          unfold Ledger
          by_cases e : x.request.to = some (me j)
          · simp only [List.filter_cons,e,decide_true,ite_true,List.map_cons,Act.said,Ledger] at h
            obtain ⟨k,l,a,b,c,d⟩ := h
            rw [ite_eq_left e]
            exact ⟨k,l,a,b,c,ih _ _ d⟩
          · simp only [List.filter_cons,e,decide_false,Bool.false_eq_true,ite_false] at h
            rw [ite_eq_right e]; exact ih _ _ h
      have paid := pays _ _ (by rw [List.map_map]; exact skip _ _ _ one) first
      have nj : ¬ j = k := Ne.symm ne
      have go := ih' free
      simp only [ite_true,nj,ite_false] at go
      exact go after ((meanwhile.run j).history (M := M j) vj).1 safe' known' paid
    · have ni : ¬ i = k := Ne.symm e
      have ⟨safe1,known1,first1⟩ := ih (by simp [ni,free]) vi vj start known first
      have vi1 := ((meanwhile.run i).history (M := M i) vi).1
      have vj1 := ((meanwhile.run j).history (M := M j) vj).1
      have go := ih' free
      by_cases f : k = j
      · subst f
        have quiet := meanwhile.waits k List.mem_cons_self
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
        exact go vi1 after safe2 known1 (more _ _ _ up first1)
      · have nj : ¬ j = k := Ne.symm f
        simp only [ni,nj,ite_false] at go
        exact go vi1 vj1 safe1 known1 first1

namespace Together
variable [Family p]

/-- **`Backed` relates what the contract `i` owes to its balance at the token `j`, and it holds in every history of the two and all others with
    them.** Debts that no field adds up are stated for each finite group of users, see `covered` for a debt that is one number. -/
theorem backed (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {safe : (M j).State → Address → Prop} {used : List String}
    (law : Guards (p j) balance safe used) {J : (M i).State → Prop} {Backed : (M i).State → Nat → Prop} (more : ∀ a n m, n ≤ m → Backed a n → Backed a m)
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → Called (h.me i) c xs → J a →
      J b ∧ (∀ x ∈ xs, x.request.to = some (h.me j) → x.request.method ∈ used ∧ x.request.Named) ∧
      ∀ n m, Ledger (h.me i) (h.me j) (xs.map fun x => (x.request,x.reply)) n m → Backed a n → Backed b m)
    (start : safe (h.life j).start (h.me i)) (known : J (h.life i).start) (first : Backed (h.life i).start (balance (h.life j).start (h.me i)))
    (agree : hearsAll (p i) (p j) = true := by hears) : Backed (h.life i).now (balance (h.life j).now (h.me i)) :=
  (h.turns.elim fun _ turns => turns.backed ne agree (fun _ _ => h.me_inj) h.mem_family law more asks nofun ((h.life i).birth (M := M i)).1 ((h.life j).birth (M := M j)).1 start known first).2.2

/-- **What the contract `i` owes is covered by its balance at the token `j`, in every history of the two and all others with them.** It
    speaks of the moments between two calls from outside. `J` is what the contract knows of its tokens. -/
theorem covered (h : Together p) {i j : ι} (ne : i ≠ j) {balance : (M j).State → Address → Nat} {safe : (M j).State → Address → Prop} {used : List String}
    (law : Guards (p j) balance safe used) {J : (M i).State → Prop} {owes : (M i).State → Int}
    (asks : ∀ a c m xs b, (M i).Valid a → (M i).Valid b → (M i).Step a c m xs b → Called (h.me i) c xs → J a →
      J b ∧ (∀ x ∈ xs, x.request.to = some (h.me j) → x.request.method ∈ used ∧ x.request.Named) ∧
      ∀ n m, Ledger (h.me i) (h.me j) (xs.map fun x => (x.request,x.reply)) n m → owes a ≤ n → owes b ≤ m)
    (start : safe (h.life j).start (h.me i)) (known : J (h.life i).start) (first : owes (h.life i).start ≤ balance (h.life j).start (h.me i)) (agree : hearsAll (p i) (p j) = true := by hears) :
    owes (h.life i).now ≤ balance (h.life j).now (h.me i) :=
  h.backed ne law (Backed := fun a n => owes a ≤ n) (fun _ _ _ le b => Int.le_trans b (Int.ofNat_le.mpr le)) asks start known first agree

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
elab "guards_law" : tactic => withGoals <| withMainContext do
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
        let one ← withLCtx {} {} <| Term.elabTermAndSynthesize (← `(fun ($v : Nat) (_ : $v < $(quote n)) => (by omega : $any))) none
        let one ← Term.exprToSyntax one
        let x ← Term.exprToSyntax x
        let (small,g) ← g.note `small (← Term.withSynthesize <| Term.elabTerm (← `($one $x $h)) none)
        -- Each `∨` is taken apart by itself: trying it on the last equation too took seconds to fail.
        let rec ways (g : MVarId) (small : FVarId) : Nat → MetaM (List MVarId)
          | 0 => return [(← Meta.subst g small)]
          | k+1 => do
            let [a,b] := (← g.cases small).toList | throwError "a choice expected"
            return (← Meta.subst a.mvarId a.fields[0]!.fvarId!) :: (← ways b.mvarId b.fields[0]!.fvarId! k)
        let gs ← ways g small (n-1)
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
  evalTactic (← `(tactic| try simp only [$[$out:term],*]))
/-- The states between the one before the call and the one after it: each field stands as an equation. The first state of the context is the one
before the call, and `b` is the one after it. What is said of such a state is said of what the equations give, and the state goes. -/
private partial def join_states (g : MVarId) (read : List FVarId := []) : MetaM MVarId := g.withContext do
  let decls := (← getLCtx).decls.toList.reduceOption.filter (!·.isImplementationDetail)
  let states ← decls.filterM fun d => return (← instantiateMVars d.type).getAppFn matches .const (.str _ "State") _
  let some t := states.tail.find? (fun d => d.userName != `b && !read.contains d.fvarId) | return g
  let says ← decls.filterM fun d => do
    unless ← isProp d.type do return false
    forallTelescope (← instantiateMVars d.type) fun _ e => do
      let some (_,l,r) := e.eq? | return false
      return l.getAppFn.isConst && l.getAppArgs[0]? == some t.toExpr && !r.containsFVar t.fvarId
  let mut thms : SimpTheorems := {}
  for d in says do thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
  let mut others := #[]
  for d in decls do
    if !says.any (·.fvarId == d.fvarId) && (← isProp d.type) && (← instantiateMVars d.type).containsFVar t.fvarId then others := others.push d.fvarId
  let ctx ← Simp.mkContext (config := {failIfUnchanged := false}) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  -- That the state is a valid one says nothing about the balance.
  let (valid,rest) := others.partition fun h => decls.any fun d => d.fvarId == h && d.type.getAppFn matches .const (.str _ "Valid") _
  let (some (_,g₁),_) ← simpGoal g ctx (fvarIdsToSimp := rest) | return g
  let mut g := g₁
  for h in valid do g ← g.tryClear h
  for d in says.reverse do g ← g.tryClear d.fvarId
  join_states (← g.tryClear t.fvarId) (t.fvarId :: read)

/-- Nobody came in while the call waited, so the state that it found afterwards is the one that it had left: `windows` says so, and
then only the state before the call and the one after it remain. -/
elab "close_windows" : tactic => do
  let one := mkIdent `one; let windows := mkIdent `windows
  evalTactic (← `(tactic| (
    try simp only [Spec.Quiet, List.forall_mem_cons, List.forall_mem_nil, List.not_mem_nil, false_implies, implies_true, and_true, true_and,
      Option.some.injEq, reduceCtorEq, forall_eq'] at $windows:ident
    repeat (obtain ⟨$one:ident,$windows:ident⟩ := $windows; subst $one:ident)
    try subst $windows:ident)))
  liftMetaTactic1 fun g => join_states g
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
      | .const n _ => [``Eq,``LE.le,``LT.lt,``Not,``Ne,``And,``Spec.Ledger].contains n
      | _ => false
    if t.containsFVar b || !plain then g ← g.tryClear d.fvarId
  return g

/-- Reads what the context says of two addresses that differ with the fact `x` about the token, and adds it to `x`. From `a.token 0 = coin`
and `a.token 1 ≠ a.token 0` it gets `a.token 1 ≠ coin`. -/
elab "note_apart " x:ident : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (ty,l,r) := (← instantiateMVars d.type).not?.bind (·.eq?) | continue
    unless (← whnfR ty).isConstOf ``Nat && l.getAppFn.isConst && r.getAppFn.isConst && l.nat?.isNone && r.nat?.isNone do continue
    let one ← Term.exprToSyntax d.toExpr
    let differ := mkIdent `differ
    let saved ← saveState
    try evalTactic (← `(tactic| (have $differ := $one; simp only [$x:ident] at $differ:ident; replace $x := And.intro $x $differ)))
    catch _ => saved.restore

/-- The specification whose steps a statement is about. -/
def stepOf (goal : Lean.Expr) : TacticM Name :=
  match goal.find? fun e => e.constName?.any fun n => n matches .str _ "Valid" with
  | some (.const (.str root _) _) => if root == ``Spec || root == ``Spec.Model then importOf goal else pure root
  | _ => importOf goal

/-- Proves for the contract that no call raises what it owes by more than its requests bring in. `known` is what it knows of its tokens,
which it never changes: equations and inequations between addresses. What the invariants of the source say about them need not stand there. -/
elab "covers_law" : tactic => withGoals <| withMainContext do
  let id := mkIdent (← stepOf (← instantiateMVars (← getMainTarget)))
  let known := mkIdent `known; let b := mkIdent `b; let apart := mkIdent `apart; let paid := mkIdent `paid
  evalTactic (← `(tactic| rintro a c m xs $b $(mkIdent `valid):ident _ $(mkIdent `step):ident ⟨$(mkIdent `real),$(mkIdent `own),$(mkIdent `stranger),$(mkIdent `windows)⟩ $known))
  -- The claim is given by functions of the state.
  liftMetaTactic1 fun g => g.withContext do
    let known ← getLocalDeclFromUserName `known
    let g ← g.replaceLocalDeclDefEq known.fvarId (← Core.betaReduce (← instantiateMVars known.type))
    g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))
  -- Of the invariants only what they say about the tokens is of use here. The rest would burden each case below.
  evalTactic (← `(tactic| have $apart := $known))
  let before ← withMainContext do return (← getLCtx).getFVarIds
  evalTactic (← `(tactic| (open_step $(mkIdent `valid) of $id; note_different; note_apart $apart)))
  liftMetaTactic1 fun g => g.withContext do
    let mut g := g
    for d in (← getLCtx).decls.toList.reduceOption.reverse do
      unless d.isImplementationDetail || before.contains d.fvarId || d.userName == `apart || d.userName == `windows do g ← g.tryClear d.fvarId
    return g
  evalTactic (← `(tactic| each_step $(mkIdent `step)))
  let mut says := #[]
  let mut told := []
  for way in ← getGoals do
    let name := match ← way.getTag with | .str _ m => m | _ => "a call"
    let ok ← closes way (← `(tactic| (
      close_windows
      refine ⟨?_,?_,?_⟩
      · write_out $b; exact $known
      · keep_only $apart
        simp [plain_name, Spec.Request.to, Spec.Request.method, Spec.Request.Named, $apart:ident]
      · intro n m $paid low
        write_out $b
        keep_plain $b
        split_small
        all_goals simp [Spec.Ledger, Spec.Request.to, Spec.Request.method, Spec.Request.args, plain_name, $apart:ident, $(mkIdent `own):ident] at *
        all_goals try simp [Spec.earned, Spec.Reply.confirms, $(mkIdent `stranger):ident] at $paid:ident
        all_goals try clear $apart
        all_goals open_ways
        all_goals omega)))
    if ok || told.contains name then continue
    told := name :: told
    says := says.push m!"{name}: could not show that it brings in what it adds to the debt"
  unless says.isEmpty do throwError "not shown\n{failed says}"
  setGoals []

end Hence.Core.Theory
