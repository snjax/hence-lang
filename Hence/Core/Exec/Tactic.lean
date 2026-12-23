import Hence.Core.Exec.Check

/-! The condition prover `core_vc`. It splits the flow of the specification by
its own cases, removes the impossible ones by arithmetic and compares results,
logs and final tables where both sides succeed. -/
namespace Hence.Core.Exec
open EVM Spec

/-! ### Shapes of a condition -/

section
variable [H : Hash] {P : Package} {m : Method} {l : Leaf} {rows : List Row} {σ : Val} {s : State}

theorem asks_fault (kind : l.kind = .fault) (long : ¬ tooShort m σ) (ro : σ.frame.readOnly = true)
    (view : m.view = false) : l.Asks P m rows σ s := by
  unfold Leaf.Asks; rw [kind]; exact ⟨long,ro,view⟩

theorem asks_reverted (kind : l.kind = .reverted) (data : l.data = [])
    (fails : ¬ tooShort m σ → m.flow P.spec false s (ctx σ.base σ.frame) (called m σ) = .fail .empty) :
    l.Asks P m rows σ s := by
  unfold Leaf.Asks; rw [kind]
  by_cases short : tooShort m σ
  · exact .inl ⟨short,by rw [data]; rfl⟩
  · exact .inr ⟨short,_,fails short,by rw [data]; rfl⟩

/-- The flow ends in this commit, and the code did the same. -/
structure Agrees (P : Package) (m : Method) (l : Leaf) (rows : List Row) (σ : Val) (s : State)
    (f : Flow) : Prop where
  done : ∃ r, f = .done r ∧ l.data.den σ = Abi.encode m.outputs r.values ∧
      l.state.logs.reverse.map (SLog.den σ) = r.logs.map (Abi.log P.spec σ.frame.owner.val) ∧
      r.state = post σ rows s

theorem asks_returned (kind : l.kind = .returned) (long : ¬ tooShort m σ)
    (agree : Agrees P m l rows σ s (m.flow P.spec false s (ctx σ.base σ.frame) (called m σ))) :
    l.Asks P m rows σ s := by
  unfold Leaf.Asks; rw [kind]; exact ⟨long,agree.done⟩

theorem agrees_settle {vs : List Nat} {logs : List Log} {us : List Update}
    (state : commit P.spec false s us = .ok (post σ rows s))
    (data : l.data.den σ = Abi.encode m.outputs vs)
    (events : l.state.logs.reverse.map (SLog.den σ) = logs.map (Abi.log P.spec σ.frame.owner.val)) :
    Agrees P m l rows σ s (settle vs logs (commit P.spec false s us)) :=
  ⟨_,by rw [state]; rfl,data,events,rfl⟩

theorem commit_still (same : s.update [] = post σ rows s) :
    commit P.spec false s [] = .ok (post σ rows s) := by
  rw [commit_nil,← same]; rfl

/-- Values of the declared types stay so if every written value fits. -/
theorem typed_post {tables : List Table} (old : Typed tables s)
    (new : ∀ r ∈ rows, ∀ t ∈ tables, t.name = r.table → t.value.has (r.value.den σ) = true) :
    Typed tables (post σ rows s) := by
  intro t mem keys
  induction rows with
  | nil => exact old t mem keys
  | cons r rows ih =>
    change t.value.has (if t.name = r.table ∧ keys = r.keys.map (W.den σ) then r.value.den σ else
      post σ rows s t.name keys) = true
    split
    · next h => exact new r List.mem_cons_self t mem h.1
    · exact ih fun x m => new x (List.mem_cons_of_mem _ m)

omit H in
theorem slice_word (x : Nat) : EVM.slice (write 32 x) 0 32 = write 32 x := by
  have := slice_all (write 32 x)
  rwa [write_length] at this

omit H in
theorem shr_zero (x n : Nat) : x >>> n = 0 ↔ x < 2^n := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos n
  omega

end

end Hence.Core.Exec

namespace Hence.Core.Verify
open Lean Meta Elab Tactic

/-- Bounds of machine words that occur in the goal or in a hypothesis. -/
elab "core_bounds " wf:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let wf ← elabTerm wf none
  let some (_,wfArgs) := (← instantiateMVars (← inferType wf)).getAppFnArgs |> fun (n,a) =>
    if n == ``Exec.Val.WF then some (n,a) else none | throwError "no valuation"
  let σ := wfArgs.back!
  let mut terms : Array Expr := #[← instantiateMVars (← goal.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do terms := terms.push (← instantiateMVars d.type)
  let mut found : Std.HashSet Expr := {}
  for t in terms do
    let hits ← IO.mkRef found
    t.forEach fun e => do
      if !e.hasLooseBVars && (e.isAppOfArity ``EVM.read 2 ||
          (e.isAppOfArity ``Exec.Val.var 2 && e.getArg! 0 == σ) ||
          e.isAppOf ``Fin.val || e.isAppOf ``World.Frame.value) then hits.modify (·.insert e)
    found ← hits.get
  let mut goal := goal
  for e in found do
    let proof? ← goal.withContext do
      if e.isAppOfArity ``EVM.read 2 then
        return some (← mkAppM ``EVM.read_lt #[e.getArg! 0,e.getArg! 1])
      else if e.isAppOfArity ``Exec.Val.var 2 then
        return some (← mkAppM ``Exec.Val.WF.var #[wf,e.getArg! 1])
      else if e.isAppOf ``Fin.val then
        return some (← mkAppM ``Fin.isLt #[e.appArg!])
      else if e.isAppOf ``World.Frame.value && (e.appArg!.isAppOf ``Exec.Val.frame) then
        return some (← mkAppM ``Exec.Val.WF.value #[wf])
      else return none
    if let some proof := proof? then
      let (_,g) ← (← goal.assert `bound (← goal.withContext (inferType proof)) proof).intro1P
      goal := g
  replaceMainGoal [goal]

end Hence.Core.Verify

namespace Hence.Core.Exec

/-- Finish a purely arithmetic goal or refute the hypotheses. -/
macro "core_arith" : tactic => `(tactic| omega)

/-- Two values written by both sides are equal. -/
macro "core_same" : tactic => `(tactic| first
  | rfl
  | (simp only [Mem.den,Chunk.den,Src.den,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Exec.slice_word,Abi.encode,Spec.flat,Option.getD_none,List.replicate,List.zip_cons_cons,
      List.zip_nil_left,List.zip_nil_right,Abi.Wire.words,Nat.reduceMul,core_word,Nat.reduceMod,
      Nat.reducePow,List.nil_append,List.cons_append]
     first | rfl | (congr 1 <;> core_arith)))

/-- Tables after the transition. Only touched places are compared. -/
macro "core_state" : tactic => `(tactic|
  (refine Exec.update_post ?_
   simp only [Spec.touched,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
     List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
   try trivial
   repeat' apply And.intro
   all_goals
     simp [Spec.deltas,Spec.result,Spec.assigned,Spec.debits,Spec.credits,Exec.post,core_word]
     try core_arith))

macro "core_commit" : tactic => `(tactic| first
  | exact Exec.commit_still rfl
  | (refine Exec.commit_still ?_; core_state)
  | (refine Spec.commit_direct (by simp) ?_ ?_ ?_ ?_ ?_ (.inr ?_)
     · simp [Spec.deltas,Spec.clash,Spec.assigned]
     · simp [Spec.deltas,Spec.funded,Spec.debits] <;> core_arith
     · simp [Spec.deltas,Spec.solved]
     · core_state
     · refine ⟨Exec.typed_post (by first | assumption | exact (‹Spec.Valid _ _›).1) ?_,?_⟩
       · simp [core_flow,Spec.Ty.has,Spec.Ty.bound,core_word] <;> core_arith
       · simp [core_flow]
     · simp [core_flow]))

/-- Case analysis of a normalized flow. Impossible cases vanish by arithmetic. -/
macro "core_split" : tactic => `(tactic| repeat' (split <;> try (exfalso; omega)))

macro "core_fails" : tactic => `(tactic|
  (core_split
   all_goals first
     | rfl
     | (exfalso; core_arith)
     | (rw [Spec.commit_short (by simp [Spec.deltas,Spec.clash,Spec.assigned])
          (by simp [Spec.deltas,Spec.funded,Spec.debits] <;> core_arith)]
        rfl)))

macro "core_succeeds" : tactic => `(tactic|
  (core_split
   all_goals first
     | (exfalso; core_arith; done)
     | refine Exec.agrees_settle ?_ ?_ ?_
   all_goals first
     | core_same; done
     | core_commit; done))

/-- One path of one method. -/
macro "core_path " l:ident L:ident m:ident fl:ident : tactic => `(tactic|
  (intro H σ s wf valid path eqs
   obtain ⟨reads,same⟩ := eqs
   simp only [$L:ident,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
     List.map_cons,List.map_nil] at reads same
   simp only [Exec.Sym.holds,$l:ident,List.forall_mem_cons,List.not_mem_nil,false_implies,
     implies_true,and_true,Exec.Fact.holds] at path
   simp only [reads,same,core_word,Spec.bool_num,ne_eq,Classical.not_not,Nat.or_eq_zero_iff,
     Exec.shr_zero,Nat.not_lt,Nat.reduceMod,Nat.reducePow,not_and,Nat.not_le] at path
   core_bounds wf
   first
   | exact Exec.asks_fault rfl (by simp [Exec.tooShort,$m:ident,Abi.words,Spec.flat,Abi.Wire.words]; omega)
       (by simp [path]) rfl
   | (refine Exec.asks_reverted rfl rfl fun long => ?_
      simp [Exec.tooShort,$m:ident,Abi.words,Spec.flat,Abi.Wire.words] at long
      rw [$fl:ident]
      core_fails)
   | (refine Exec.asks_returned rfl
        (by simp [Exec.tooShort,$m:ident,Abi.words,Spec.flat,Abi.Wire.words]; omega) ?_
      rw [$fl:ident]
      core_succeeds)))

/-- One path that no method selector reaches. -/
macro "core_idle " l:ident : tactic => `(tactic| first
  | exact .inl ⟨rfl,rfl⟩
  | (refine .inr fun {H} σ wf path => ?_
     simp only [Exec.Sym.holds,$l:ident,List.forall_mem_cons,List.not_mem_nil,false_implies,
       implies_true,and_true,Exec.Fact.holds,core_word,Spec.bool_num,ne_eq,Classical.not_not,
       Nat.or_eq_zero_iff,Exec.shr_zero,Nat.not_lt,Nat.reduceMod,Nat.reducePow] at path
     core_bounds wf
     core_arith))

/-- The flow of a literal method as nested cases over arguments and tables. -/
macro "core_normal " m:ident ev:ident er:ident : tactic => `(tactic|
  (simp [$m:ident,$ev:ident,$er:ident,Exec.called,ctx,Abi.values,Abi.head,Abi.words,Abi.Wire.words,
     List.range,List.range.loop,Spec.Method.flow,core_flow,Spec.Frame.eval,Spec.Frame.evalAll,
     Spec.Frame.bind,Spec.Expr.eval,Spec.evalAll,Spec.Op.apply,Spec.Change.eval,Spec.Reason.eval,
     Spec.Ctx.get,Spec.accepts,Spec.flat,Spec.Slot.accepts,Spec.Ty.has,Spec.Ty.bound,
     Spec.Wire.carries]))

end Hence.Core.Exec
