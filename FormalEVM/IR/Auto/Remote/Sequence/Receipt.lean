import FormalEVM.IR.Auto.Remote.Sequence.Batch
import Lean.Meta.Tactic.Generalize

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

/-- Join a skipped or executed token collection after its checked arithmetic.
Both paths must reach the very same suffix with a bounded result. -/
theorem receiptJoin {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
    {p : Prop} [Decidable p] {skip send tail : Trace}
    {left right : DSL.Fixed.Flow Nat} {k : Nat → DSL.Fixed.Flow (Result σ)}
    {ws xs : List Nat} {a b c d : Nat}
    {current : Nat → Nat} {warm : Nat → Bool} {refund : Int}
    (skipped : (∀ clk a b c d w r es z, z < modulus →
       tail.eval data i e clk es Q (z::xs) ⟨current,w,r,es⟩ (a::b::c::d::ws) (k z)) →
       skip.eval data i e clock logs Q xs ⟨current,warm,refund,logs⟩ (a::b::c::d::ws)
         (DSL.Fixed.Flow.bind left k))
    (called : (∀ clk a b c d w r es z, z < modulus →
       tail.eval data i e clk es Q (z::xs) ⟨current,w,r,es⟩ (a::b::c::d::ws) (k z)) →
       send.eval data i e clock logs Q xs ⟨current,warm,refund,logs⟩ (a::b::c::d::ws)
         (DSL.Fixed.Flow.bind right k))
    (join : ∀ clk a b c d w r es z, z < modulus →
       tail.eval data i e clk es Q (z::xs) ⟨current,w,r,es⟩ (a::b::c::d::ws) (k z)) :
    Trace.eval data i e clock logs Q (if p then skip else send) xs
      ⟨current,warm,refund,logs⟩ (a::b::c::d::ws)
      (DSL.Fixed.Flow.bind (if p then left else right) k) := by
  by_cases h : p
  · simpa only [h,ite_true] using skipped join
  · simpa only [h,ite_false] using called join

variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State}

theorem branchPositive {p : Prop} [Decidable p] {k : Unit → DSL.Fixed.Flow (Result σ)}
    (room : xs.length ≤ 1022)
    (ok : tail.eval data i e clock logs Q xs t ws (k ())) :
    Trace.eval data i e clock logs Q (if p then tail else .revert) xs t ws
      (DSL.Fixed.Flow.bind (liftM (guard p : Option Unit)) k) := by
  by_cases h : p
  · simp [h,guard,DSL.Fixed.Flow.bind]
    exact ok
  · simp only [h,ite_false,Trace.eval,room,true_and]
    simp [guard]
    rfl

open Lean Elab Tactic Meta

private partial def receiptTail (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isAppOf ``Trace.calc then return e.appArg!
  if e.isAppOf ``Trace.branch then return ← receiptTail e.appFn!.appArg!
  if e.isAppOf ``Trace.op || e.isAppOf ``Trace.mload || e.isAppOf ``Trace.boundedLoad then return ← receiptTail e.appArg!
  failure

/-- Hide the continuation while normalizing checked arithmetic. Its equation is
restored after replay, so it contributes no premise to the certificate. -/
elab "suspend_tail" k:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let p := t.appArg!.consumeMData
  unless p.isAppOf ``DSL.Fixed.Flow.bind do failure
  let (_, next) ← g.generalize #[{expr := p.appArg!, xName? := some k.getId, hName? := some `tail_eq}]
  replaceMainGoal [next]

/-- Locate the next common arithmetic exit on the skipped-call arm.
The join theorem requires both paths to prove that exact continuation. -/
elab "receipt_step" suf:ident bindK:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Trace.eval do failure
  let b := t.appFn!.appFn!.appFn!.appFn!.appArg!.consumeMData
  unless b.isAppOf ``ite do failure
  let tail ← receiptTail b.appFn!.appArg!
  let (_,g) ← g.generalize #[{expr := tail, xName? := some suf.getId, hName? := some `suffix_eq},
      {expr := t.appArg!.consumeMData.appArg!, xName? := some bindK.getId, hName? := some `cont_eq}]
  replaceMainGoal [g]
  evalTactic (← `(tactic| refine receiptJoin (tail := $suf:ident) ?_ ?_ ?_))

macro "receive_optional" "[" basics:ident,* "]" "[" args:ident,* "]" : tactic => `(tactic|
  (receipt_step suffix cont
   · intro join
     sequence_machine [reducedWord,$[$args:ident],*]
     sequence_schedule [$[$args:ident],*]
     apply join
     assumption
   · intro join
     sequence_machine [DSL.Fixed.Flow.bind,Bind.bind,Pure.pure,flowAssoc,$[$args:ident],*]
     try sequence_read
     scheduled_send
     try sequence_read
     sequence_schedule [$[$args:ident],*]
     apply join
     assumption
   subst suffix cont
   intro clk a1 a2 a3 a4 w r es z hz
   unfold modulus at hz
   sequence_machine [$[$basics:ident],*]))


/-- Shared settlement after the batch. Arithmetic is normalized before the
continuation is substituted. This keeps conversion independent of the size
of the remote-call tree. -/
macro "settle_receipts" hist:ident off:ident layout:ident supplyBound:ident condition:ident
    "word_bounds" "[" limits:ident,* "]"
    "arith_rules" block:ident "[" mathRules:ident,* "]"
    "post_rules" "[" calls:ident,* "]"
    "events" "[" logRules:ident,* "]" : tactic => `(tactic|
  (as_aux_lemma =>
     generalize hp : DSL.Fixed.Flow.bind _ _ = q
     replay_stages [
       (simp (config := {implicitDefEqProofs := false}) [Bind.bind,Pure.pure,nonzeroDivision,-Nat.reducePow,
         guardTrue,$condition:ident,$block:ident,$[$mathRules:ident],*] at hp
        try simp only [scalePow,scaleProduct] at hp),
       sequence_flatten hp,
       subst q,
       sequence_schedule [$[$limits:ident],*],
       (try simp [*,reducedWord,-Nat.reducePow]
        first
        | refine branchPositive (by simp) ?_
        | (simp only [Nat.pos_iff_ne_zero,ne_eq]; refine branchGuard (by simp) ?_)
        as_aux_lemma =>
          sequence_machine [$hist:ident,$off:ident,$layout:ident]
          sequence_schedule [$[$limits:ident],*]
          try sequence_machine [$hist:ident,$off:ident,$layout:ident,reducedWord,$supplyBound:ident,$condition:ident]
          sequence_schedule [$[$limits:ident],*]
          try simp [*,reducedWord,-Nat.reducePow]
          apply Sequence.branchInsist
          case denied =>
            sequence_simp []
            all_goals decide +kernel
          sequence_machine [$hist:ident,$off:ident,$layout:ident,$[$calls:ident],*]
          scheduled_send
          sequence_schedule [$[$limits:ident],*]
          simp [*,reducedWord,quotientBound,-Nat.reducePow]
          sequence_simp [$[$limits:ident],*,$hist:ident,$off:ident,$layout:ident,quotientBound,$[$logRules:ident],*]
          all_goals repeat' apply And.intro
          all_goals first | sequence_payload | decide +kernel | rfl)]))

/-- Replay initial funding and subsequent deposits from a word-indexed batch.
Zero inputs are rejected during initial funding. In the active case, each
optional external collection must rejoin the checked update with one word.
The unfolding rules are hints. The trace, DSL and input bounds remain checked. -/
macro "replay_batch_entry" count:num flag:ident "using" trace:ident layout:ident
    "with" "[" boundsRules:ident,* "]"
    "trace_rules" "[" ops:ident,* "]"
    "model" "[" semRules:ident,* "]"
    "initial_rules" "[" initial:ident,* "]"
    "collect_rules" unpack:ident field:ident "[" moves:ident,* "]"
    "arith_rules" block:ident "[" mathRules:ident,* "]"
    "post_rules" "[" calls:ident,* "]"
    "events" "[" logRules:ident,* "]" : tactic => `(tactic|
  (refine addWrite ⟨rfl,?_⟩ True.intro
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   simp only [$[$boundsRules:ident],*,modulus] at bounds
   apply Remote.Sequence.viaWord 4
   intro data bound v hv
   by_cases killed : $flag:ident a = true
   · simp only [$trace:ident, ↓Sequence.atFlag, ↓reduceIte, overlay, $layout:ident, killed]
     sequence_simp [admitted,fromWords,List.range_succ,replaceWord,killed,bound,hv]
   as_aux_lemma =>
     generalize hp : admitted _ _ _ _ _ = prog
     sequence_machine [history,$trace:ident,killed,$layout:ident,$[$ops:ident],*]
     as_aux_lemma =>
       replay_stages [
         linearize_remote hp [hv,bound,killed,$[$semRules:ident],*],
         sequence_flatten hp,
         subst prog,
         sequence_schedule [bounds,bound,hv],
         sequence_read,
         (rename_i supply hs warm
          simp only [reducedWord hs]
          split
          case isFalse nonempty => as_aux_lemma =>
              suspend_tail nextPart
              generalize hp : DSL.Fixed.Flow.bind _ _ = q
              sequence_machine [history,killed,$layout:ident,nonempty,$[$ops:ident],*]
              replay_stages [
                (simp (config := {implicitDefEqProofs := false}) [Bind.bind,Pure.pure,nonzeroDivision,-Nat.reducePow,
                  guardTrue,nonempty,$[$initial:ident],*] at hp
                 try simp only [scalePow,scaleProduct] at hp),
                sequence_flatten hp,
                subst q,
                sequence_schedule [bounds,bound,hv],
                subst nextPart,
                (simp (config := {implicitDefEqProofs := false}) [↓$unpack:ident,$field:ident,nonempty,↓flowAssoc,DSL.Fixed.Flow.bind,guardTrue,-Nat.reducePow]
                 as_aux_lemma =>
                  iterate $count:num receive_optional [history,killed,$layout:ident] [history,killed,$layout:ident,hs,nonempty,bounds,bound,hv,$field:ident,$[$moves:ident],*]
                  settle_receipts history killed $layout:ident hs nonempty word_bounds [bounds,bound,hv]
                    arith_rules $block:ident [$[$mathRules:ident],*]
                    post_rules [$[$calls:ident],*] events [$[$logRules:ident],*])]
          case isTrue empty => as_aux_lemma =>
              sequence_machine [history,killed,$layout:ident,empty,$unpack:ident,$field:ident,flowAssoc,DSL.Fixed.Flow.bind]
              iterate $count:num
                split
                · next zero =>
                    sequence_machine [empty,zero,history,killed,$layout:ident,DSL.Fixed.Flow.bind]
                rename_i positiveV
                sequence_machine [$[$moves:ident],*,positiveV,positive,empty,history,killed,$layout:ident,$field:ident,DSL.Fixed.Flow.bind,Bind.bind,Pure.pure,flowAssoc]
                try sequence_read
                scheduled_send
                try sequence_read
                sequence_schedule [bounds,bound,hv]
              settle_receipts history killed $layout:ident hs empty word_bounds [bounds,bound,hv]
                arith_rules $block:ident [$[$mathRules:ident],*]
                post_rules [$[$calls:ident],*] events [$[$logRules:ident],*])]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence

