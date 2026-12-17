import FormalEVM.IR.Auto.Remote.Sequence.Domain
import FormalEVM.IR.Auto.Remote.Sequence.Schedule
import FormalEVM.IR.Auto.Remote.Linear

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 64000
theorem branchStep {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {time : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {no yes : Trace} {d k x : Nat}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} :
    Trace.eval data i e time logs Q (.branch d no yes) (k::x::xs) t ws prog =
      if k = d ∧ xs.length ≤ 1024 then
        Trace.eval data i e time logs Q (if x = 0 then no else yes) xs t ws prog
      else False := by
  by_cases h : x = 0 <;> simp [Trace.eval,h]

variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

/-- Both successors must rejoin at the same subtraction and continuation.
Keep the word operation until bounds are available at the arithmetic edge. -/
theorem differenceJoin {d x y : Nat} :
    Trace.eval data i e clock logs Q
      (.branch d
        (.op (.swap 1) (.op (.next .label) (.op (.next (.binary .sub)) tail)))
        (.op (.next .label) (.op (.next (.binary .sub)) tail)))
      (d :: flag (y < x) :: x :: y :: xs) t ws prog =
      if (x::y::xs).length ≤ 1024 then
        tail.eval data i e clock logs Q
          (((max x y + modulus - min x y) % modulus) :: xs) t ws prog
      else False := by
  rw [branchStep]
  by_cases room : (x::y::xs).length ≤ 1024
  · have less : xs.length + 1 ≤ 1024 := by simp at room; omega
    by_cases lt : y < x
    · simp [Proof.flag_zero,lt,Trace.eval,safeOp,EmitOp.eval,WP.Op.exec,Checked.Plain.word,
        Nat.max_eq_left (Nat.le_of_lt lt),Nat.min_eq_right (Nat.le_of_lt lt),less] at room ⊢
    · have le : x ≤ y := Nat.le_of_not_lt lt
      simp [Proof.flag_zero,lt,Trace.eval,safeOp,EmitOp.eval,WP.Op.exec,Checked.Plain.word,
        Nat.max_eq_right le,Nat.min_eq_left le,less] at room ⊢
  · simp only [room, and_false, ite_false]

/-- Match the DUP2/DUP2/GT diamond before symbolic branch splitting.
The transient stack peak and the push width remain proof obligations. -/
theorem absBlock {x y d w : Nat} (width : 1 ≤ w ∧ w ≤ 32) :
    Trace.eval data i e clock logs Q
      (.op (.dup 2) (.op (.dup 2) (.op (.next (.binary .gt)) (.op (.next (.push w d))
      (.branch d
        (.op (.swap 1) (.op (.next .label) (.op (.next (.binary .sub)) tail)))
        (.op (.next .label) (.op (.next (.binary .sub)) tail)))))))
      (x::y::xs) t ws prog =
      if xs.length + 4 ≤ 1024 then
        tail.eval data i e clock logs Q
          (((max x y + modulus - min x y) % modulus) :: xs) t ws prog
      else False := by
  by_cases ok : xs.length + 4 ≤ 1024
  · have h3 : xs.length + 3 ≤ 1024 := by omega
    have h2 : xs.length + 2 ≤ 1024 := by omega
    have l2 : xs.length + 2 < 1024 := by omega
    have l3 : xs.length + 3 < 1024 := by omega
    simp [↓differenceJoin,Trace.eval, safeOp, EmitOp.eval, WP.Op.exec, Checked.Plain.word,
      width,ok,h2,h3,l2,l3]
  · have l3 : ¬ xs.length + 3 < 1024 := by omega
    simp [Trace.eval, safeOp, EmitOp.eval, ok,l3]

theorem reducedDifference {x y : Nat} (hx : x < 2^256) (hy : y < 2^256) :
    (max x y + 2^256 - min x y) % 2^256 = max x y - min x y :=
  subValue (by omega) (Nat.le_trans (Nat.min_le_left x y) (Nat.le_max_left x y))

theorem scaleEdge {x k d w : Nat} (width : 1 ≤ w ∧ w ≤ 32) (pos : 0 < k) :
    Trace.eval data i e clock logs Q
      (.op (.dup 2) (.op (.dup 2) (.mul (.op (.swap 2) (.op (.dup 3)
      (.op (.next (.binary .div)) (.op .xor (.op (.next (.push w d)) (.branch d tail .revert)))))))))
      (x::k::xs) t ws prog =
    edge (xs.length + 4 ≤ 1024) (DSL.Checked.Bin.mul.eval k x)
      (fun z v => tail.eval data i e clock logs Q (z::xs) t ws v) prog := by
  rw [scaleBlock width pos]
  by_cases fits : k*x < modulus <;>
    simp [edge,DSL.Checked.Bin.eval,DSL.Checked.mul,Nat.mul_comm x k,fits,
      ← show modulus = 2^256 from rfl]

theorem binEdge {op : DSL.Checked.Bin} {d x y : Nat} :
    Trace.eval data i e clock logs Q (.calc op d tail) (x::y::xs) t ws prog =
    edge (x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024) (op.eval x y)
      (fun z v => tail.eval data i e clock logs Q (z::xs) t ws v) prog := by
  simp only [Trace.eval,edge,Arithmetic.eval,and_assoc]

theorem kernelEdge {k : Kernel} {ret : Nat} :
    Trace.eval data i e clock logs Q (.kernel k ret tail) xs t ws prog =
    let args := xs.take k.arity
    let rest := xs.drop (k.arity + 1)
    edge (xs = args ++ ret::rest ∧ args.length = k.arity ∧ Checked.Words args ∧ k.accepts args ∧
      rest.length + k.reserve ≤ 1024) (k.apply args)
      (fun z v => tail.eval data i e clock logs Q (z::rest) t ws v) prog := by
  simp only [Trace.eval,edge,Kernel.eval,and_assoc]

theorem flagT : flag True = 1 := rfl
theorem flagF : flag False = 0 := rfl

theorem pairedAsk {req : Request} {resume : Reply → DSL.Fixed.Flow (Result σ)}
    {ret : World.Execution.StaticRead.Resume} {k : Nat → (Nat → Bool) → DSL.Fixed.Flow (Result σ) → Prop}
    (ready : readOK req ∧ xs = argsFor req ret (xs.drop (5 + (ret.rest []).length)) ∧
      ws = Token.words req (ws.drop (req.args.length+1)) ∧ (xs.drop (5 + (ret.rest []).length)).length ≤ 1017)
    (reverted : resume .reverted = .fail)
    (bad : resume .malformed = .fail)
    (ok : ∀ n, n < 2^256 → ∀ warm, k n warm (resume (.returned [n]))) :
    asks ret xs ws k (.call req resume) := by
  exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, reverted, bad, ok⟩

/-- The two sides independently construct the early return condition.
We split on the shared condition only once, after matching the word. -/
theorem branchInsist {p : Prop} [Decidable p] {yes no : Trace} {msg : String}
    {k : Unit → DSL.Fixed.Flow (Result σ)}
    (ok : yes.eval data i e clock logs Q xs t ws (k ()))
    (denied : no.eval data i e clock logs Q xs t ws (.reason msg)) :
    Trace.eval data i e clock logs Q (if p then yes else no) xs t ws
      ((DSL.Fixed.insist p msg).bind k) := by
  by_cases h : p <;> simp only [DSL.Fixed.insist,h,ite_true,ite_false,DSL.Fixed.Flow.bind] <;> assumption

/-- A typed guard may reach its denial edge only with representable arguments.
    Make this an explicit proof obligation even if the runtime outcome is empty. -/
theorem branchRequireOr {p : Prop} [Decidable p] {yes no : Trace} {decl : ErrorDecl}
    {values : List Nat} {k : Unit → DSL.Fixed.Flow (Result σ)}
    (ok : yes.eval data i e clock logs Q xs t ws (k ()))
    (fit : ¬p → decl.accepts values = true)
    (denied : ∀ h : ¬p, no.eval data i e clock logs Q xs t ws
      (.reason (.custom decl values (fit h)))) :
    Trace.eval data i e clock logs Q (if p then yes else no) xs t ws
      ((DSL.Fixed.requireOr p decl values).bind k) := by
  unfold DSL.Fixed.requireOr
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left h]
    exact ok
  · rw [ite_eq_right h, ite_eq_right h, dite_eq_left (fit h)]
    exact denied h

/-- Validate the closed declaration, then use the symbolic ABI word checker
    in the rejection branch. No successful path needs an error payload. -/
macro "sequence_error_fit" : tactic => `(tactic|
  (try intro
   rw [ErrorDecl.accepts, Bool.and_eq_true]
   refine ⟨by decide +kernel, ?_⟩
   conv => lhs; arg 1; cbv
   simp [DSL.Fixed.accepts, Atom.accepts, addrBound, quotientBound, subBound, -Nat.reducePow, *]
   all_goals omega))

/-- Keep storage offsets small while suppressing reduction of every 256-bit power. -/
theorem shortIndex {k : Nat} (small : k < 65536) : k % 2^256 = k :=
  Nat.mod_eq_of_lt (Nat.lt_trans small (by decide +kernel))

/-- Visit the machine independently of the DSL. Leave the program and unknown
branches opaque. Check the ABI, operands and memory when a call is paired. -/
macro "sequence_machine" "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {implicitDefEqProofs := false, maxSteps := 320000})
      [↓Sequence.atFlag, ↓Sequence.atIndex, ↓Sequence.branchStep, ↓Sequence.absBlock, ↓Sequence.scaleEdge, replaceWord,
       ↓Sequence.binEdge, ↓Sequence.kernelEdge, flagF, flagT,
       ↓Sequence.nextStep, Sequence.continueStep, ↓Sequence.askStep, ↓Sequence.directStep, ↓Sequence.sendStep,
       ↓Sequence.Trace.eval, safeOp, World.Execution.AbiCall.Ack.compat,
       World.Execution.AbiCall.Ack.consumed, World.Execution.AbiCall.Ack.rest, Journal.fits,
       Journal.grow, Journal.record, ↓alignedWindow, ↓leadingWindow,
       ↓WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, ↓EmitOp.eval, -Nat.reducePow,
       List.getElem?_cons_zero, List.getElem?_cons_succ, World.Execution.context,
       Checked.Plain.word, Proof.xor_zero, Proof.flag_zero, Storage.State.touch,
       stored, FrameProof.logs, storeOverlay, cover, overlay, modulus, DSL.Fixed.action, DSL.Fixed.ackAction,
       DSL.Fixed.query, Sparse.put_nil_next, extend_cons_next, extend_cons_zero,
       extend_nil_next, extend_nil_zero, shortIndex, $[$rules:ident],*]))

macro "sequence_read" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine pairedAsk ?_ rfl rfl ?_
   · simp [readOK,argsFor,World.Execution.StaticRead.Resume.rest,Token.words,Header.layout,encoded, *, -Nat.reducePow, $[$rules:ident],*]
     finish_sequence
   intro n hn warm
   simp only [DSL.Fixed.Flow.bind,hn,ite_true]))

/-- Require agreement at every potentially failing arithmetic edge. Continue
with fresh arbitrary successful words, even across interleaved scalar reads. -/
macro "sequence_align" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' first
   | ((try schedule_edge); refine paired ?_ ?_ ?_)
   | (intro z h; unfold modulus at h)
   | sequence_read [$[$rules:ident],*]
   all_goals try simp [*,reducedWord,reducedDifference,-Nat.reducePow,DSL.Checked.Bin.eval,
     mulComm,Checked.words_cons,Checked.words_nil,modulus,timeBound,quotientBound,Nat.mod_eq_of_lt, $[$rules:ident],*]
   all_goals try decide +kernel
   all_goals try rfl))

macro "sequence_align" : tactic => `(tactic| sequence_align [])
macro "sequence_read" : tactic => `(tactic| sequence_read [])

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
