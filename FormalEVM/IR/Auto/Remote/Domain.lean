import FormalEVM.IR.Auto.Remote.Replay

/-! A graph can be replayed once for each allowed index, plus one symbolic
rejection for the full complement. The semantic side still decodes the raw
ABI value. No assumption of an in-range or even canonical input is needed. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed
set_option maxHeartbeats 1200000

def guarded {σ : Type} (pre : σ → Storage.State → Prop) (encode : σ → List Nat)
    (d : Endpoint σ) (t : Trace) (atByte v : Nat) : Prop :=
  ∀ (j : World.Execution.State) (f : World.Frame) (a : σ) (s : Storage.State), pre a s →
    ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval (replaceWord data atByte v) (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val (!d.header.view) (Agrees encode d.header s) [] s []
        (admitted d a j f (replaceWord data atByte v))

theorem ofGuarded {σ : Type} {pre : σ → Storage.State → Prop} {encode : σ → List Nat}
    {d : Endpoint σ} {t : Trace} {atByte limit : Nat}
    (denied : ∀ n, ¬ n < limit → n < 2^256 → guarded pre encode d t atByte n)
    (ok : ∀ n, n < limit → guarded pre encode d t atByte n) :
    Implements pre encode d t := by
  intro j f a s ready
  apply viaWord atByte
  intro data bound v hv
  exact indexCases limit denied ok v hv j f a s ready data bound

/-- Collapse the common one-byte bounds gate before traversing its success
    path. In particular a failed index does not unfold any calculation. -/
theorem atIndex {σ : Type} {i : Input} {e : Storage.Env}
    {data : Nat → Nat} {clock : Nat} {held : Bool} {Q : Postcondition σ}
    {s : Storage.State} {t : Trace} {prog : DSL.Fixed.Flow (Result σ)}
    {limit offset reject : Nat} :
    Trace.eval data i e clock held Q
      (.op (.next (.push 1 limit))
       (.op (.next (.push 1 offset))
       (.op (.next .input)
       (.op (.next (.binary .lt))
       (.op (.next .iszero)
       (.op (.next (.push 1 reject))
       (.branch reject t .revert))))))) [] s [] prog ↔
    if data offset < limit then t.eval data i e clock held Q [] s [] prog
    else prog = .fail := by
  by_cases ok : data offset < limit <;>
    simp [Trace.eval,safeOp,WP.Op.exec,EmitOp.eval,Checked.Plain.word,Proof.flag_zero,ok]

/-- The first guard must reject before an unsupported query or write can
    escape. It remains active for valid signed encodings of negative values. -/
macro "reject_index" "[" rules:ident,* "]" : tactic => `(tactic|
  (intro n bad hn j f a s ready data bound
   have hx := deniedIndex bad hn
   simp only [↓atIndex,replaceWord,ite_true,↓reduceIte,bad,$[$rules:ident],*]
   remote_simp [admitted,fromWords,List.range_succ,replaceWord,bad,hn,hx,bound,
     $[$rules:ident],*]
   all_goals finish_remote))

end FormalEVM.IR.Auto.FrameProof.Remote
