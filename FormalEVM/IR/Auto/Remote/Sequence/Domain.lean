import FormalEVM.IR.Auto.Remote.Sequence.Replay

/-! Bound an indexed action without assuming a canonical ABI word. A
machine may check an emergency switch before reading the public index.
The disabled arm has to reject for every raw input just like the DSL. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
set_option maxHeartbeats 1200000

def guarded {σ : Type} (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (t : Trace) (atByte v : Nat) : Prop :=
  ∀ (j : World.Execution.State) (f : World.Frame) (a : σ) (s : Storage.State),
    s.logs = j.ledger.state.logs → pre a s →
    ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval (replaceWord data atByte v) (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val j.ledger.state.logs (Agrees encode d.header s) [] s []
        (admitted d a j f (replaceWord data atByte v))

theorem ofGuarded {σ : Type} {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    {d : Endpoint σ} {t : Trace} {atByte limit : Nat}
    (denied : ∀ n, ¬ n < limit → n < 2^256 → guarded pre encode d t atByte n)
    (ok : ∀ n, n < limit → guarded pre encode d t atByte n) :
    Implements pre encode d t := by
  intro j f a s history ready
  apply viaWord atByte
  intro data bound v hv
  exact indexCases limit denied ok v hv j f a s history ready data bound

variable {σ : Type} {i : Input} {e : Storage.Env}
  {data : Nat → Nat} {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
  {s : Storage.State} {t : Trace} {prog : DSL.Fixed.Flow (Result σ)}
  {limit offset reject slot : Nat}

theorem atIndex :
    Trace.eval data i e clock logs Q
      (.op (.next (.push 1 limit))
       (.op (.next (.push 1 offset))
       (.op (.next .input)
       (.op (.next (.binary .lt))
       (.op (.next .iszero)
       (.op (.next (.push 1 reject))
       (.branch reject t .revert))))))) [] s [] prog ↔
    if data offset < limit then t.eval data i e clock logs Q [] s [] prog
    else prog = .fail := by
  by_cases ok : data offset < limit <;>
    simp [Trace.eval,safeOp,WP.Op.exec,EmitOp.eval,Checked.Plain.word,Proof.flag_zero,ok]

theorem atFlag :
    Trace.eval data i e clock logs Q
      (.op (.next (.push 1 slot))
        (.op (.next .load)
          (.op (.next (.push 1 reject))
            (.branch reject t .revert)))) [] s [] prog ↔
    if s.current slot = 0 then t.eval data i e clock logs Q [] (s.touch slot) [] prog
    else prog = .fail := by
  by_cases ok : s.current slot = 0 <;>
    simp [Trace.eval,safeOp,WP.Op.exec,EmitOp.eval,ok]

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
