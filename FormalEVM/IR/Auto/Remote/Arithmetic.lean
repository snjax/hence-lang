import FormalEVM.IR.Auto.Remote.Linear

/-! Split a binary ABI discriminant before replay. The invalid branch still
    quantifies over all other words. Keep the two legal branches separate
    until the kernel has checked their return or exact refusal.

    The first simplifier only reduces machine instructions. The second pass
    produces obligations over ordinary Nat expressions with no recursive
    contextual simplification. Each guard becomes one normalized hypothesis
    before the mathematical program is simplified on that path. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed

macro "replay_remote_bool" num:num "[" rules:ident,* "]" "model" "[" semRules:ident,* "]" : tactic => `(tactic|
  (refine addWrite ?_ True.intro
   refine ⟨rfl,?_⟩
   intro j f a s ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaWord $num
   intro data bound
   refine booleanCases ?_ ?_ ?_
   case refine_1 =>
     intro n bad hn
     remote_simp [admitted,fromWords,List.range_succ,replaceWord,bad,bound,$[$rules:ident],*]
   all_goals
     generalize hp : admitted _ _ _ _ _ = prog
     simp (config := {implicitDefEqProofs := false, maxSteps := 140000}) only [Std.le_refl, ↓reduceIte,
       Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, Nat.reduceLeDiff,
       Nat.reduceSub, Nat.reduceEqDiff, Nat.reduceBEq, Nat.zero_add, Nat.add_zero,
       and_true, true_and, and_self, false_and, and_false, ite_true, ite_false, eq_self, ne_eq, not_false_eq_true, not_true_eq_false,
       true_implies, false_implies, implies_true, Bool.not_true, Bool.not_false,
       List.length_cons, List.length_nil, List.take_succ_cons, List.drop_succ_cons,
       List.take_zero, List.drop_zero, List.take_nil, List.drop_nil, List.cons_append,
       List.nil_append, List.cons.injEq, Option.getD_some, List.tail_cons,
       List.getElem_cons_zero, List.getElem_cons_succ, getElem?_pos,
       Sparse.get_cons_next, Sparse.get_cons_zero, Sparse.put_cons_next, Sparse.put_nil_zero,
       Sparse.put_cons_zero, Sparse.get_nil, ↓nextStep, continueStep, ↓askStep, ↓branchStep, ↓Trace.eval, safeOp, ↓WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, ↓EmitOp.eval,
       List.getElem?_cons_zero, List.getElem?_cons_succ, replaceWord, Sparse.put_nil_next, extend_nil_zero,
       extend_nil_next, extend_cons_zero, extend_cons_next,
       ↓verifyKernel, ↓verifyMul, ↓verifyDiv, ↓verifyAdd, ↓verifySub, timeBound,
       Checked.words_cons,Checked.words_nil,
       World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
       Storage.State.touch, stored, logs, storeOverlay, cover, overlay, modulus, action, query,
       $[$rules:ident],*]
     simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [admitted, fromWords, action, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
       Endpoint.admit, Header.accepts, DSL.Fixed.accepts, Atom.accepts, replaceWord, bound,
       applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind, -Nat.reducePow,
       $[$rules:ident],*] at hp
     simp only [modulus] at bounds
     simp (config := {implicitDefEqProofs := false, maxSteps := 140000}) only [
       verifyGuard,verifyCall,Checked.words_cons, Checked.words_nil, modulus, bounds, bound, timeBound,
       subBound, quotientBound, Nat.mod_eq_of_lt, Nat.reduceAdd, Nat.reduceLeDiff,
       and_true, true_and, true_implies, implies_true]
     subst prog
     repeat' first | apply And.intro |
       (intro fact
        try simp [*,bound, -Nat.reducePow, -Nat.not_lt, ← Nat.not_lt, -Nat.not_le, subBound,quotientBound,Nat.mod_eq_of_lt] at fact)
     all_goals
       try simp (config := {implicitDefEqProofs := false,maxSteps := 28000}) [*, bound,
          -Nat.reducePow, -Nat.not_lt, ← Nat.not_lt, Nat.mod_eq_of_lt,subBound,quotientBound,DSL.Fixed.Flow.bind, DSL.Checked.mul,DSL.Checked.div,DSL.Checked.add,DSL.Checked.sub,Option.bind_eq_bind,
         checkedBind,refusedBind,decimalStep, $[$semRules:ident],*]
     all_goals first | assumption | omega |
       (try remote_simp [bound,bounds,Checked.words_cons,Checked.words_nil,quotientBound,Nat.mod_eq_of_lt,Nat.mul_comm,$[$rules:ident],*])
     all_goals finish_remote))

end FormalEVM.IR.Auto.FrameProof.Remote
