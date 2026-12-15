import FormalEVM.IR.Auto.Remote.Sequence.Indexed

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State}

/-- Compare the checked guard with the reverting jump before evaluating
the successful path. The denial must fit the actual revert stack. -/
theorem branchGuard {p : Prop} [Decidable p] {k : Unit → DSL.Fixed.Flow (Result σ)}
    (room : xs.length ≤ 1022)
    (ok : tail.eval data i e clock logs Q xs t ws (k ())) :
    Trace.eval data i e clock logs Q (if p then .revert else tail) xs t ws
      (DSL.Fixed.Flow.bind (liftM (guard (¬p) : Option Unit)) k) := by
  by_cases h : p
  · simp only [h,ite_true,Trace.eval,room,true_and]
    simp [guard]
    rfl
  · simp [h,guard,DSL.Fixed.Flow.bind]
    exact ok

theorem addComm (x y : Nat) : DSL.Checked.add x y = DSL.Checked.add y x := by
  unfold DSL.Checked.add
  rw [Nat.add_comm]

/-- Prove an optional call once at a join point. The continuation must
tolerate every first and third scratch word, arbitrary callback effects on
the clock, account warmth, refund and logs. The storage and other memory
words still have to match on both paths. -/
theorem optionalMove {p : Prop} [Decidable p] {send : Trace} {effect : DSL.Fixed.Flow Unit}
    {k : Unit → DSL.Fixed.Flow (Result σ)} {x y z : Nat}
    {current : Nat → Nat} {warm : Nat → Bool} {refund : Int}
    (moved : (∀ clk a b w r es,
       tail.eval data i e clk es Q xs ⟨current,w,r,es⟩ (a::y::b::ws) (k ())) →
       send.eval data i e clock logs Q xs ⟨current,warm,refund,logs⟩ (x::y::z::ws)
         (DSL.Fixed.Flow.bind effect k))
    (join : ∀ clk a b w r es,
       tail.eval data i e clk es Q xs ⟨current,w,r,es⟩ (a::y::b::ws) (k ())) :
    Trace.eval data i e clock logs Q (if p then tail else send) xs
      ⟨current,warm,refund,logs⟩ (x::y::z::ws)
      (DSL.Fixed.Flow.bind (if p then .done () else effect) k) := by
  by_cases h : p
  · simp only [h,ite_true,DSL.Fixed.Flow.bind]
    apply join
  · simp only [h,ite_false]
    exact moved join

theorem mintTag : 0x40c10f19 =
    EVM.methodID (⟨"mint",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩ : Header).canonical := by decide +kernel

theorem burnTag : 2043438992 =
    EVM.methodID (⟨"burnFrom",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩ : Header).canonical := by decide +kernel

theorem admittedMove (name : String) (a : World.Address) {n : Nat} (fits : n < 2^256) :
    (⟨name,[.scalar .address,.scalar .uint],[.scalar .bool],false⟩ : Header).accepts [a.val,n] = true := by
  simp [Header.accepts,Header.layout,Field.layout,DSL.Fixed.accepts,Atom.accepts,fits]

macro "scheduled_send" : tactic => `(tactic|
  (refine pairedSend ?_ ?_ ?_
   · simp [Token.valid,Token.stack,Token.words,World.Execution.AbiCall.Ack.rest,World.Execution.AbiCall.Ack.consumed,
       World.Execution.AbiCall.Ack.compat,Header.layout,encoded, *, -Nat.reducePow]
     repeat' apply And.intro
     all_goals first | exact mintTag | exact burnTag | exact transferFromTag | exact tokenTransferTag |
       (apply admittedMove; solve_by_elim) |
       (apply transferFromAdmitted; solve_by_elim) | rfl | decide +kernel | finish_sequence
   · ack_cases
   intro clk v warm refund events
   try simp only [DSL.Fixed.Flow.bind]))

macro "sequence_pay" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine optionalMove ?_ ?_
   · sequence_machine [DSL.Fixed.Flow.bind,$[$rules:ident],*]
     intro join
     scheduled_send
     apply join
   intro clk a b warm refund events
   sequence_machine [DSL.Fixed.Flow.bind,$[$rules:ident],*]))

/-- Finish both local checks before advancing to the next bounded word.
An unmatched operation is left as the first goal, with its continuation intact. -/
macro "sequence_schedule" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
     try schedule_edge
     refine paired ?_ ?_ ?_
     · simp [*,reducedWord,reducedDifference,-Nat.reducePow,DSL.Checked.Bin.eval,
         mulComm,addComm,Nat.max_comm,Nat.min_comm,subBound,Nat.max_lt,quotientBound,
         Checked.words_cons,Checked.words_nil,modulus,timeBound,Nat.mod_eq_of_lt,$[$rules:ident],*]
       all_goals first | rfl | decide +kernel
     · first | rfl | (simp [*,reducedWord,reducedDifference,-Nat.reducePow,DSL.Checked.Bin.eval,
         mulComm,addComm,Nat.max_comm,Nat.min_comm,subBound,Nat.max_lt,quotientBound,$[$rules:ident],*]
                      done)
     intro z h
     unfold modulus at h))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
