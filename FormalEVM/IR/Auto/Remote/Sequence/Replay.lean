import FormalEVM.IR.Auto.Remote.Sequence.Split
import FormalEVM.IR.Auto.Remote.Replay
import FormalEVM.IR.Auto.Remote.Sequence.Table
import FormalEVM.IR.Auto.Remote.Sequence.Consequences

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000

theorem tokenTransferTag : 0xa9059cbb =
    EVM.methodID (⟨"transfer",[.scalar .address,.scalar .uint],[.scalar .bool],false⟩ : Header).canonical := by decide +kernel

theorem acceptedTransfer {a v : Nat} (addr : a < 2^160) (bound : v < 2^256) :
    DSL.Fixed.accepts [.address,.uint] [a,v] = true := by
  simp [DSL.Fixed.accepts, Atom.accepts, addr, bound]

theorem reducedWord {x : Nat} (h : x < 2^256) : x % 2^256 = x := Nat.mod_eq_of_lt h

theorem positive (v : Nat) : 0 < v ↔ v ≠ 0 := Nat.pos_iff_ne_zero

/-- Compute the ABI payload in word units, including a possible zero suffix.
This avoids expanding every symbolic MSTORE into individual byte writes. -/
theorem alignedWindow (ws : List Nat) (off n : Nat)
    (atWord : off % 32 = 0) (size : n % 32 = 0) :
    EVM.slice (payload ws) off n =
      payload (((ws.drop (off/32)).take (n/32)) ++
        List.replicate (n/32-(ws.drop (off/32)).length) 0) := by
  have h := Journal.window ws (off/32) (n/32)
  rw [show 32*(off/32) = off by omega, show 32*(n/32) = n by omega] at h
  exact h

theorem emptyWindow (data : EVM.Bytes) (off : Nat) :
    EVM.slice data off 0 = [] := by simp [EVM.slice]


/-- Keep the unvisited continuation as data until the instruction has produced
its stack. Premature simplification under a hypothetical stack was quadratic
in the suffix length, and repeated arithmetic branches aggravated it. -/
def continueStep {σ : Type} (data : Nat → Nat) (i : EVM.Input) (e : Storage.Env)
    (time : Nat) (logs : List Storage.Log) (Q : Postcondition σ) (tail : Trace)
    (ws : List Nat) (prog : DSL.Fixed.Flow (Result σ)) : Option (List Nat × Storage.State) → Prop
  | some (ys,u) => if ys.length ≤ 1024 then tail.eval data i e time logs Q ys u ws prog else False
  | none => False

theorem nextStep {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {time : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} {op : WP.Op} :
    Trace.eval data i e time logs Q (.op (.next op) tail) xs t ws prog =
      continueStep data i e time logs Q tail ws prog (op.exec data i e xs t) := by
  simp only [Trace.eval,safeOp,EmitOp.eval,true_and]
  cases op.exec data i e xs t <;> rfl


/-- For a nonzero factor the quotient of the low word by that factor
recovers the other operand exactly when multiplication fits. Check the
shortened branch against the same DSL edge as a generic checked MUL. -/
theorem scaleBlock
    {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}
    {x k d w : Nat} (width : 1 ≤ w ∧ w ≤ 32) (pos : 0 < k) :
    Trace.eval data i e clock logs Q
      (.op (.dup 2) (.op (.dup 2) (.mul (.op (.swap 2) (.op (.dup 3)
      (.op (.next (.binary .div)) (.op .xor (.op (.next (.push w d)) (.branch d tail .revert)))))))))
      (x::k::xs) t ws prog =
    (xs.length + 4 ≤ 1024 ∧ (¬ x*k < modulus → prog = .fail) ∧
      (x*k < modulus → tail.eval data i e clock logs Q ((x*k)::xs) t ws prog)) := by
  prove_scale_block Trace.eval xs x k width pos

/-- An ABI Error(string) can start at byte 28 and end on a word
boundary. Discarding the suffix keeps arbitrary scratch data symbolic. -/
theorem leadingWindow (ws : List Nat) (off n : Nat)
    (size : (off + n) % 32 = 0) (bound : off + n ≤ 32 * ws.length) :
    EVM.slice (payload ws) off n = (payload (ws.take ((off+n)/32))).drop off := by
  have endAt : (payload (ws.take ((off+n)/32))).length = off+n := by
    rw [payload_size,List.length_take]
    omega
  rw [EVM.sliceTaken (by rw [payload_size]; exact bound)]
  have h : (payload ws).take (off+n) = payload (ws.take ((off+n)/32)) := by
    have whole : payload ws = payload (ws.take ((off+n)/32)) ++ payload (ws.drop ((off+n)/32)) := by
      rw [payload,payload,payload,← List.flatMap_append,List.take_append_drop]
    rw [whole]
    simpa only [endAt] using List.take_left (l₁ := payload (ws.take ((off+n)/32))) (l₂ := payload (ws.drop ((off+n)/32)))
  simpa [List.drop_take] using congrArg (List.drop off) h

macro "sequence_reduce " contextual:term:max "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {contextual := $contextual, implicitDefEqProofs := false, maxSteps := 300000}) [Models, program, Agrees, asks, sends,
    -Nat.not_lt, ← Nat.not_lt, Trace.eval, safeOp, Token.valid, Token.stack, Token.words, AbiCall.Ack.rest,AbiCall.Ack.consumed, AbiCall.Ack.compat, positive, WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, ↓EmitOp.eval, WP.words, -Nat.reducePow,
    List.getElem?_cons_zero, List.getElem?_cons_succ, readOK, operands, argsFor, World.Execution.StaticRead.Resume.rest, encoded, putWord,
    Sparse.put_nil_next, Sparse.extend_eq, Journal.fits, Journal.grow, Journal.record,
    ↓emptyWindow, ↓alignedWindow, ↓leadingWindow, Eventful.encodeLog, Eventful.select, wellFormed,
    payload,
    World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
    Storage.State.touch, stored, logs, storeOverlay, cover,
    Atom.accepts, Atom.decode, Field.layout, Field.decode,
    Endpoint.admit, action, ackAction, query, Header.accepts, Header.layout, DSL.Fixed.accepts,
    applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
    Surface.params, Surface.message, overlay, modulus, wordBound, addrBound, DSL.Checked.sub,
    reducedWord, subGuard, subValue, subBound, $[$rules:ident],*]))

macro "sequence_simp" "[" rules:ident,* "]" : tactic =>
  `(tactic| sequence_reduce true [$[$rules:ident],*])

/-- A typed rejection adds another branch below the ABI check. First reduce
    its instruction spine without rebuilding the branch context at each
    step. Plain sequences are cheaper in one pass. The rule list is only a
    scheduling hint: finish_sequence still has to close every obligation. -/
macro "sequence_admitted" "[" rules:ident,* "]" : tactic => do
  if rules.getElems.any (fun r => r.getId.eraseMacroScopes == `reasonData) then
    `(tactic| (sequence_reduce false [$[$rules:ident],*]
               all_goals try sequence_simp [$[$rules:ident],*]))
  else
    `(tactic| sequence_simp [$[$rules:ident],*])

macro "ack_cases" : tactic => `(tactic|
  (funext r
   cases r with
   | returned vals =>
     match vals with
     | [] => first | rfl | (simp only [DSL.Fixed.Flow.bind,Token.resume, *,ite_false,ite_true]; try rfl)
     | [1] => first | rfl | (simp only [DSL.Fixed.Flow.bind,Token.resume, *,ite_false,ite_true]; try rfl)
     | 1 :: _ :: _ => rfl
     | 0 :: _ => rfl
     | (_+2) :: _ => rfl
   | _ => rfl))

macro "sequence_payload" : tactic => `(tactic|
  (event_accepts
   conv => lhs; arg 1; cbv
   simp [DSL.Fixed.accepts,Atom.accepts,addrBound,quotientBound,subBound,-Nat.reducePow, *]
   done))

/-- Validate the closed declaration, then use the symbolic ABI word checker
    in the rejection branch. No successful path needs an error payload. -/
macro "sequence_error_fit" : tactic => `(tactic|
  (try intro
   rw [ErrorDecl.accepts, Bool.and_eq_true]
   refine ⟨by decide +kernel, ?_⟩
   conv => lhs; arg 1; cbv
   simp [DSL.Fixed.accepts, Atom.accepts, addrBound, quotientBound, subBound, -Nat.reducePow, *]
   all_goals omega))

/- Keep ABI tuple validation separate from the exact byte comparison. A
    noncanonical value must not be hidden by a generic closure mismatch. -/
open Lean Elab Meta Tactic in
elab "finish_sequence_other" : tactic => withMainContext do
  let t ← getMainTarget
  if let some (ty, lhs, _) := t.eq? then
    if lhs.isAppOf ``ErrorDecl.accepts then
      try
        evalTactic (← `(tactic| sequence_error_fit))
      catch _ =>
        let decl := lhs.appFn!.appArg!
        let fields ← whnf (mkApp (mkConst ``ErrorDecl.inputs) decl)
        throwError "cannot prove canonical ABI arguments for {decl} {fields} with {lhs.appArg!} \
          on the failing guard (address < 2^160, bool < 2, uint256 < 2^256)"
      return
    if ← isDefEq ty (mkConst ``EVM.Bytes) then
      throwError "cannot verify ABI byte payload against the DSL\n{t}"
  evalTactic (← `(tactic| ack_cases))

macro "finish_sequence" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro
   all_goals first | (exact acceptedAddress _) | (exact tokenBalanceTag) | (exact tokenTransferTag) |
     (exact tokenSupplyTag) | sequence_payload | (apply acceptedTransfer <;> omega) | decide +kernel | rfl | (simp; done) | omega | finish_sequence_other))

theorem viaWords {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {t : Trace} {s : Storage.State}
    (valid : d.header.accepts (Surface.params d.header (World.Pure.input f)) = true)
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval data (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val j.ledger.state.logs Q [] s []
        (transition d a j f data)) :
    Models j f Q t [] s [] (program d a j f) := by
  unfold program DSL.Fixed.Endpoint.admit
  simp only [valid, ite_true]
  exact proof (WP.words (World.Pure.input f)) (fun _ => wordBound _)

theorem viaAdmitted {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {t : Trace} {s : Storage.State}
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) →
      t.eval data (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val j.ledger.state.logs Q [] s []
        (admitted d a j f data)) :
    Models j f Q t [] s [] (program d a j f) :=
  proof (WP.words (World.Pure.input f)) (fun _ => wordBound _)

/-- Retain the public ABI acceptance test for arbitrary input words. The
bound variable may be a noncanonical boolean, a negative signed index, or
a word with dirty high bits. There is no call-admission premise. -/
theorem viaWord {j : World.Execution.State} {f : World.Frame} {σ : Type} {a : σ}
    {d : Endpoint σ} {Q : Postcondition σ} {t : Trace} {s : Storage.State}
    (atByte : Nat)
    (proof : ∀ data : Nat → Nat, (∀ n, data n < 2^256) → ∀ v, v < 2^256 →
      t.eval (replaceWord data atByte v) (World.Pure.input f) (World.Execution.context j f)
        j.ledger.state.timestamp.val j.ledger.state.logs Q [] s []
        (admitted d a j f (replaceWord data atByte v))) :
    Models j f Q t [] s [] (program d a j f) := by
  let data := WP.words (World.Pure.input f)
  have same : replaceWord data atByte (data atByte) = data := by
    funext k
    by_cases h : k = atByte <;> simp [replaceWord,h]
  have h := proof data (fun _ => wordBound _) (data atByte) (wordBound _)
  rw [same] at h
  exact h

/-- Split a single byte offset and prove the same machine trace both on
admitted values and on all other words, including negative signed inputs. -/
macro "guard_sequence" atByte:num "cases" limit:num "[" rules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaWord $atByte
   intro data bound
   refine indexCases $limit ?_ ?_
   case refine_1 =>
     intro n bad hn
     have hx := deniedIndex bad hn
     sequence_simp [admitted,fromWords,List.range_succ,replaceWord,bad,hn,hx,
       bound,bounds,history,$[$rules:ident],*]
     all_goals finish_sequence
   repeat' first | refine emptyIndex | refine splitIndex ?_ ?_
   all_goals sequence_simp [admitted,fromWords,List.range_succ,replaceWord,
     bound,bounds,history,$[$rules:ident],*]
   all_goals finish_sequence))

macro "one_boolean_sequence" atByte:num "[" rules:ident,* "]" : tactic =>
  `(tactic| guard_sequence $atByte cases 2 [$[$rules:ident],*])

macro "one_index_sequence" atByte:num limit:num "[" rules:ident,* "]" : tactic =>
  `(tactic| guard_sequence $atByte cases $limit [$[$rules:ident],*])

/-- Decode the DSL and reduce the machine independently. This avoids
    re-expanding the program beneath every opcode and call continuation. -/
macro "one_sequence" "[" rules:ident,* "]" "model" "[" semRules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaWords
   · simp [action, ackAction, query, Header.accepts, Header.layout, DSL.Fixed.accepts, Atom.accepts,
        Field.layout, Surface.params, List.range_succ, -Nat.reducePow, wordBound]
   intro data bound
   generalize hp : transition _ _ _ _ _ = prog
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [↓scaleBlock, ↓arithmeticMul, ↓arithmeticDiv, ↓arithmeticSub, ↓arithmeticAdd, ↓nextStep, continueStep, ↓askStep, ↓directStep, ↓sendStep, AbiCall.Ack.compat, AbiCall.Ack.consumed, AbiCall.Ack.rest, ↓Trace.eval, safeOp, ↓WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, ↓EmitOp.eval, -Nat.reducePow,
      List.getElem?_cons_zero, List.getElem?_cons_succ, putWord, Sparse.put_nil_next,
      Sparse.extend_eq, Journal.fits, Journal.grow, Journal.record, emptyWindow, alignedWindow,
      World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
      Storage.State.touch, stored, logs, storeOverlay, cover, overlay, modulus, action, ackAction, query,
      $[$rules:ident],*]
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [transition, fromWords, action, ackAction, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
       applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind, -Nat.reducePow,
       $[$rules:ident],*] at hp
   subst prog

   all_goals sequence_simp [bound,bounds,history,$[$rules:ident],*, $[$semRules:ident],*]
   all_goals finish_sequence))

macro "one_sequence" "[" rules:ident,* "]" : tactic =>
  `(tactic| one_sequence [$[$rules:ident],*] model [])

macro "replay_sequence" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro | one_sequence [$[$rules:ident],*] model []))

macro "one_sequence_input" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaAdmitted
   intro data bound
   sequence_admitted [admitted,fromWords,List.range_succ,cleanWord,ne_eq,bound,bounds,history,$[$rules:ident],*]
   all_goals finish_sequence))

macro "replay_sequence_inputs" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro | one_sequence_input [$[$rules:ident],*]))

macro "replay_sequence_math" "[" rules:ident,* "]" "model" "[" semRules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro |
     one_sequence [Kernel.eval, arithmeticMul, arithmeticDiv, arithmeticAdd, arithmeticSub,
       timeBound,modulus,Checked.words_cons,Checked.words_nil,$[$rules:ident],*]
       model [DSL.Checked.mul,scaleFits,scaleFitsSwap,Nat.mul_comm,Nat.add_comm,nonzeroLeft,nonzeroRight,Nat.mul_ne_zero,
         DSL.Checked.div,DSL.Checked.add,Option.bind_eq_bind,
         checkedBind,refusedBind,quotientBound,decimalStep,$[$semRules:ident],*]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
