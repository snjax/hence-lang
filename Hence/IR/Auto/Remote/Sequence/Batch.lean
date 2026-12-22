import Hence.IR.Auto.Remote.Sequence.Staged

namespace Hence.IR.Auto.FrameProof.Remote.Sequence
open EVM

/-- Fuse two rewrites before descending into the continuation. Lifting an
entire Option tree first and reassociating Flow afterwards leaves kernel
conversion with nested recursors for every projected intermediate record. -/
theorem flattenBind {α β γ : Type} (x : Option α) (f : α → Option β)
    (k : β → DSL.Fixed.Flow γ) :
    DSL.Fixed.Flow.bind (liftM (x.bind f)) k =
    DSL.Fixed.Flow.bind (liftM x) (fun a => DSL.Fixed.Flow.bind (liftM (f a)) k) := by
  cases x <;> rfl

theorem flattenSome {α β : Type} (x : α) (k : α → DSL.Fixed.Flow β) :
    DSL.Fixed.Flow.bind (liftM (some x)) k = k x := rfl

macro "sequence_flatten" p:ident : tactic => `(tactic|
  simp (config := {implicitDefEqProofs := false}) [↓flattenBind,↓flattenSome,↓flowAssoc,
    DSL.Fixed.Flow.bind, -Nat.reducePow] at $p:ident)

/-- A sequence of conditional token transfers sharing one continuation.
The number of calls is inferred by matching the next guarded transfer. -/
macro "scheduled_payouts" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat sequence_pay [$[$rules:ident],*]))

/-- Normalizing an event declaration can expose word bounds before
    sequence_payload sees the ABI tuple. Reuse the checked arithmetic facts. -/
macro "sequence_event_field" : tactic => `(tactic|
  first | assumption | (apply quotientBound; assumption) | sequence_payload | decide +kernel | rfl)

/-- Replay a batch withdrawal with a remote supply read, a nonempty guard,
a slippage check, one mandatory call and zero or more optional transfers.
No assumptions on their return values are introduced by this tactic. -/
macro "replay_batch_exit" flag:ident "using" trace:ident layout:ident
    "with" "[" boundsRules:ident,* "]"
    "trace_rules" "[" ops:ident,* "]"
    "model" "[" semRules:ident,* "]"
    "arith_rules" block:ident "[" mathRules:ident,* "]"
    "post_rules" "[" calls:ident,* "]"
    "events" "[" logRules:ident,* "]" : tactic => `(tactic|
  (refine addWrite ⟨rfl,?_⟩ True.intro
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   simp only [modulus,$[$boundsRules:ident],*] at bounds
   apply Remote.Sequence.viaWord 4
   intro data bound v hv
   by_cases killed : $flag:ident a = true
   · simp only [$trace:ident, ↓Sequence.atFlag, ↓reduceIte, overlay, $layout:ident, killed]
     sequence_simp [admitted,fromWords,List.range_succ,replaceWord,killed,bound,hv]
   as_aux_lemma =>
     generalize hp : admitted _ _ _ _ _ = prog
     sequence_machine [history,$trace:ident,killed,$layout:ident,$[$ops:ident],*]
     as_aux_lemma =>
       linearize_remote hp [hv,bound,killed,$[$semRules:ident],*]
       sequence_binds hp
       subst prog
       sequence_align [bounds,bound,hv]
       split
       · next empty =>
          simp [empty,$block:ident,guard,Sequence.Trace.eval]
          rfl
       next nonempty =>
        as_aux_lemma =>
          generalize hp : DSL.Fixed.Flow.bind _ _ = q
          sequence_machine [history,killed,$layout:ident,$[$ops:ident],*]
          replay_stages [
            (simp (config := {implicitDefEqProofs := false}) [Bind.bind,Pure.pure,nonzeroDivision,-Nat.reducePow,
               guardTrue,nonempty,$block:ident,$[$mathRules:ident],*] at hp
             try simp only [scalePow,scaleProduct] at hp),
            sequence_flatten hp,
            subst q,
            sequence_schedule [bounds,bound,hv],
            (refine branchGuard (by simp) ?_
             as_aux_lemma =>
               sequence_machine [history,killed,$layout:ident]
               sequence_schedule [bounds,bound,hv]
               apply Sequence.branchInsist
               case denied =>
                 sequence_simp []
                 all_goals decide +kernel
               sequence_machine [history,killed,$layout:ident,$[$calls:ident],*]
               scheduled_send
               simp only [Bind.bind,flowAssoc,DSL.Fixed.Flow.bind]
               as_aux_lemma =>
                 scheduled_payouts [$layout:ident,history,killed]
                 sequence_schedule [bounds,bound,hv]
                 simp [*,reducedWord,quotientBound,-Nat.reducePow]
                 sequence_simp [bound,bounds,hv,history,killed,$layout:ident,quotientBound,$[$logRules:ident],*]
                 all_goals repeat' apply And.intro
                 all_goals sequence_event_field)]))

end Hence.IR.Auto.FrameProof.Remote.Sequence

