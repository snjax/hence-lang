import FormalEVM.IR.Auto.Remote.Sequence.Linear
import FormalEVM.IR.Auto.Remote.Sequence.Pair

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution

theorem pairedSend {σ : Type} {req : Request} {resume : Reply → DSL.Fixed.Flow (Result σ)}
    {mode : AbiCall.Ack} {ret : Nat} {xs ws : List Nat}
    {k : Nat → Nat → (Nat → Bool) → Int → List Storage.Log → DSL.Fixed.Flow (Result σ) → Prop}
    (ready : let rest := xs.drop (if mode.compat then 8 else 7)
             Token.valid req = true ∧ xs = Token.stack req mode ret rest ∧
             ws = Token.words req (ws.drop (req.args.length+1)) ∧
             (mode.rest req.target ret rest).length ≤ 1017)
    (ack : resume = Token.resume mode.compat (resume (.returned [1])))
    (ok : ∀ clk v warm refund events, k clk v warm refund events (resume (.returned [1]))) :
    sends mode ret xs ws k (.call req resume) := by
  exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, ack, ok⟩

theorem transferFromTag : 0x23b872dd =
    EVM.methodID (⟨"transferFrom",[.scalar .address,.scalar .address,.scalar .uint],
      [.scalar .bool],false⟩ : Header).canonical := by decide +kernel

theorem transferFromAdmitted (a b : World.Address) {n : Nat} (fits : n < 2^256) :
    (⟨"transferFrom",[.scalar .address,.scalar .address,.scalar .uint],
      [.scalar .bool],false⟩ : Header).accepts [a.val,b.val,n] = true := by
  simp [Header.accepts,Header.layout,Field.layout,DSL.Fixed.accepts,Atom.accepts,fits]

theorem narrowIndex {n : Nat} (h : n < 65536) : n < 2^127 :=
  Nat.lt_trans h (by decide +kernel)

macro "sequence_send" : tactic => `(tactic|
  (refine pairedSend ?_ ?_ ?_
   · simp [Token.valid,Token.stack,Token.words,AbiCall.Ack.rest,AbiCall.Ack.compat,
       Header.layout,encoded, *, -Nat.reducePow]
     repeat' apply And.intro
     all_goals first | exact transferFromTag | exact tokenTransferTag |
       (apply transferFromAdmitted; solve_by_elim) | rfl | decide +kernel | finish_sequence
   · ack_cases
   intro clk v warm refund events
   try simp only [DSL.Fixed.Flow.bind]))

/-- Enumerate only admitted index pairs. All other inputs are a separate
proof obligation, including repeated indices and non-canonical ABI words. -/
theorem pairs {n : Nat} {P : Nat → Nat → Prop}
    (rows : ∀ u, u < n → ∀ v, v < n → u ≠ v → P u v) :
    ∀ u v, distinct n u v → P u v := fun u v h => rows u h.1 v h.2.1 h.2.2

macro "split_pairs" : tactic => `(tactic|
  (refine pairs ?_
   repeat' first | refine emptyIndex | refine splitIndex ?_ ?_
   all_goals first | (intro same; exact False.elim (same rfl)) | intro))

/-- Follow the checked operations up to the minimum-output test, then
check its error payload and the successful storage, transfer and log suffix. -/
macro "sequence_suffix" bounds:ident bound:ident history:ident killed:ident layout:ident
    "[" post:ident,* "]" : tactic => `(tactic|
  (sequence_align [$bounds:ident,$bound:ident]
   sequence_send
   sequence_align [$bounds:ident,$bound:ident]
   apply Sequence.branchInsist
   case denied =>
     sequence_simp []
     all_goals decide +kernel
   sequence_machine [$history:ident,$killed:ident,$layout:ident]
   sequence_align [$bounds:ident,$bound:ident]
   all_goals try sequence_simp [$bound:ident,$bounds:ident,$history:ident,$killed:ident,$layout:ident,quotientBound,$[$post:ident],*]
   all_goals repeat' first | apply And.intro | intro
   all_goals first | (event_accepts; conv => lhs; arg 1; cbv
                      simp [DSL.Fixed.accepts,Atom.accepts,narrowIndex,quotientBound,-Nat.reducePow, *]
                      done) | finish_sequence))

/-- Normalize the machine and model independently. Abstract the arithmetic block
while exposing the calls so conversion cannot evaluate it on symbolic inputs.
The auxiliary lemmas are kernel-checked boundaries for each normalization pass. -/
macro "replay_indexed" flag:ident "using" trace:ident layout:ident
    "with" "[" boundsRules:ident,* "]" "trace_rules" "[" ops:ident,* "]"
    "model" "[" semRules:ident,* "]" "arith_rules" block:ident "[" mathRules:ident,* "]"
    "post_rules" "[" post:ident,* "]" : tactic => `(tactic|
  (refine addWrite ?_ True.intro
   intro j f a s history ready data bound
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   simp only [$[$boundsRules:ident],*] at bounds
   by_cases killed : $flag:ident a = true
   · simp only [$trace:ident, ↓Sequence.atFlag, ↓reduceIte, overlay, $layout:ident, killed]
     sequence_simp [admitted,fromWords,List.range_succ,pairWords,replaceWord,killed,bound]
   as_aux_lemma =>
     generalize hp : admitted _ _ _ _ _ = prog
     sequence_machine [history,$trace:ident,atDistinct,pairWords,killed,$layout:ident,$[$ops:ident],*]
     as_aux_lemma =>
       linearize_remote hp [narrowIndex,bound,killed,pairWords,$[$semRules:ident],*]
       as_aux_lemma =>
         generalize eqx : $block:ident = opaqueCall at hp
         as_aux_lemma =>
           sequence_binds hp
           as_aux_lemma =>
             subst opaqueCall
             as_aux_lemma =>
               simp (config := {implicitDefEqProofs := false})
                 [Bind.bind,Pure.pure,nonzeroDivision,-Nat.reducePow,$[$mathRules:ident],*] at hp
               as_aux_lemma =>
                 try simp only [scalePow] at hp
                 as_aux_lemma =>
                   sequence_binds hp
                   as_aux_lemma =>
                     simp only [modulus] at bounds
                     as_aux_lemma =>
                       subst prog
                       sequence_suffix bounds bound history killed $layout [$[$post:ident],*]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
