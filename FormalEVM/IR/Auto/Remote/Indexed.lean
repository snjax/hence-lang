import FormalEVM.IR.Auto.Remote.Sequence.Indexed

/-! Replay an indexed view and a state-changing wrapper around the same checked
computation. The index rejection proof remains separate. Each admitted index
uses the same replay plan, without enumerating amounts or external answers. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed

macro "view_machine" "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {implicitDefEqProofs := false, maxSteps := 320000})
      [↓atIndex, ↓branchStep, replaceWord, ↓binEdge, ↓kernelEdge, Sequence.flagF, Sequence.flagT,
       ↓nextStep, continueStep, ↓askStep, ↓Trace.eval, safeOp, ↓WP.Op.exec, ↓dupTop, ↓swapNext,
       ↓swapThird, ↓EmitOp.eval, -Nat.reducePow, List.getElem?_cons_zero, List.getElem?_cons_succ,
       World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero, Storage.State.touch,
       stored, FrameProof.logs, storeOverlay, cover, overlay, modulus, DSL.Fixed.action,
       DSL.Fixed.query, Sparse.put_nil_next, extend_cons_next, extend_cons_zero,
       extend_nil_next, extend_nil_zero, Sequence.shortIndex, $[$rules:ident],*]))

macro "view_read" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine matchingCall ?_ ?_
   · simp [readOK,operands,Header.layout,encoded, *, -Nat.reducePow, $[$rules:ident],*]
     finish_remote
   intro n hn warm
   simp only [DSL.Fixed.Flow.bind,hn,ite_true]))

macro "view_align" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' first
   | (refine paired ?_ ?_ ?_)
   | (intro z h; unfold modulus at h)
   | view_read [$[$rules:ident],*]
   all_goals try simp [*,Sequence.reducedWord,-Nat.reducePow,DSL.Checked.Bin.eval,
     mulComm,Checked.words_cons,Checked.words_nil,modulus,timeBound,quotientBound,Nat.mod_eq_of_lt, $[$rules:ident],*]
   all_goals try decide +kernel
   all_goals try rfl))
macro "replay_view_index" trace:ident layout:ident
    "with" "[" boundsRules:ident,* "]" "trace_rules" "[" ops:ident,* "]"
    "model" "[" semRules:ident,* "]" "arith_rules" block:ident "[" mathRules:ident,* "]" :
    tactic => `(tactic|
  (repeat' first | refine emptyIndex | refine splitIndex ?_ ?_
   all_goals
     refine addWrite ?_ True.intro
     intro j f a s ready data bound
     obtain ⟨fits,bounds⟩ := ready
     rw [expand fits]
     simp only [modulus,$[$boundsRules:ident],*] at bounds
     generalize hp : admitted _ _ _ _ _ = prog
     view_machine [$trace:ident,$layout:ident,$[$ops:ident],*]
     as_aux_lemma =>
       replay_checked hp prog using $block
         model [Sequence.narrowIndex,bound,$[$semRules:ident],*]
         arith_rules [$[$mathRules:ident],*]
         finish_with
           (view_align [bounds,bound]
            all_goals remote_simp [bound,bounds,quotientBound,$layout:ident]
            all_goals finish_remote)))

namespace Sequence
macro "replay_write_index" flag:ident "using" trace:ident layout:ident
    "with" "[" boundsRules:ident,* "]" "trace_rules" "[" ops:ident,* "]"
    "model" "[" semRules:ident,* "]" "arith_rules" block:ident "[" mathRules:ident,* "]"
    "post_rules" "[" post:ident,* "]" : tactic => `(tactic|
  (repeat' first | refine emptyIndex | refine splitIndex ?_ ?_
   all_goals
     refine addWrite ?_ True.intro
     intro j f a s history ready data bound
     obtain ⟨fits,bounds⟩ := ready
     rw [expand fits]
     simp only [modulus,$[$boundsRules:ident],*] at bounds
     by_cases killed : $flag:ident a = true
     · simp only [$trace:ident, ↓Sequence.atFlag, ↓reduceIte, overlay, $layout:ident, killed]
       sequence_simp [admitted,fromWords,List.range_succ,replaceWord,killed,bound]
     generalize hp : admitted _ _ _ _ _ = prog
     sequence_machine [killed,history,$trace:ident,$layout:ident,$[$ops:ident],*]
     as_aux_lemma =>
       replay_checked hp prog using $block
         model [killed,narrowIndex,bound,$[$semRules:ident],*]
         arith_rules [$[$mathRules:ident],*]
         finish_with
           (sequence_align [bounds,bound]
            apply Sequence.branchInsist
            case denied =>
              sequence_simp []
              all_goals decide +kernel
            sequence_machine [history,killed,$layout:ident]
            sequence_align [bounds,bound]
            all_goals try sequence_simp
              [history,killed,$layout:ident,bounds,bound,quotientBound,$[$post:ident],*]
            all_goals finish_sequence)))

end Sequence
end FormalEVM.IR.Auto.FrameProof.Remote
