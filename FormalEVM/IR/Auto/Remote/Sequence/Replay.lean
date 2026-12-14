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

macro "sequence_simp" "[" rules:ident,* "]" : tactic => `(tactic|
  (simp (config := {contextual := true, implicitDefEqProofs := false, maxSteps := 300000}) [Models, program, Agrees, asks, sends,
    -Nat.not_lt, ← Nat.not_lt, Trace.eval, safeOp, Token.valid, Token.stack, Token.words, AbiCall.Ack.rest, AbiCall.Ack.compat, positive, WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, EmitOp.eval, WP.words, -Nat.reducePow,
    List.getElem?_cons_zero, List.getElem?_cons_succ, readOK, operands, encoded, putWord,
    Sparse.put_nil_next, Sparse.extend_eq, Journal.fits, Journal.grow, Journal.record,
    ↓emptyWindow, ↓alignedWindow, Eventful.encodeLog, Eventful.select, wellFormed,
    payload,
    World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
    Storage.State.touch, stored, logs, storeOverlay, cover,
    Atom.accepts, Atom.decode, Field.layout, Field.decode,
    Endpoint.admit, action, query, Header.accepts, Header.layout, DSL.Fixed.accepts,
    applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
    Surface.params, Surface.message, overlay, modulus, wordBound, addrBound, DSL.Checked.sub,
    subGuard, subValue, subBound, $[$rules:ident],*]))

macro "ack_cases" : tactic => `(tactic|
  (funext r
   cases r with
   | returned vals =>
     match vals with
     | [] => rfl
     | [1] => rfl
     | 1 :: _ :: _ => rfl
     | 0 :: _ => rfl
     | (_+2) :: _ => rfl
   | _ => rfl))

macro "finish_sequence" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro
   all_goals first | (exact acceptedAddress _) | (exact tokenBalanceTag) | (exact tokenTransferTag) |
     (apply acceptedTransfer <;> omega) | rfl | (simp; done) | ack_cases))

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

theorem indexCases (limit : Nat) {P : Nat → Prop}
    (bad : ∀ n, ¬ n < limit → n < 2^256 → P n)
    (ok : ∀ n, n < limit → P n) : ∀ n, n < 2^256 → P n := by
  by_cases b : limit = 2
  · subst limit
    exact booleanCases bad (ok 0 (by decide)) (ok 1 (by decide))
  exact fun n hn => if h : n < limit then ok n h else bad n h hn

theorem deniedIndex {n limit : Nat} (bad : ¬ n < limit)
    (fits : n < 2^256) :
    DSL.Fixed.index (signed n) limit = none := by
  unfold DSL.Fixed.index signed
  split <;> split <;> first | rfl | omega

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
macro "one_sequence" "[" rules:ident,* "]" : tactic => `(tactic|
  (refine ⟨rfl,?_⟩
   intro j f a s history ready
   obtain ⟨fits,bounds⟩ := ready
   rw [expand fits]
   try simp only [$[$rules:ident],*] at bounds
   apply viaWords
   · simp [action, query, Header.accepts, Header.layout, DSL.Fixed.accepts, Atom.accepts,
        Field.layout, Surface.params, List.range_succ, -Nat.reducePow, wordBound]
   intro data bound
   generalize hp : transition _ _ _ _ _ = prog
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [↓askStep, ↓sendStep, AbiCall.Ack.compat, Trace.eval, safeOp, WP.Op.exec, ↓dupTop, ↓swapNext, ↓swapThird, EmitOp.eval, -Nat.reducePow,
      List.getElem?_cons_zero, List.getElem?_cons_succ, putWord, Sparse.put_nil_next,
      Sparse.extend_eq, Journal.fits, Journal.grow, Journal.record, emptyWindow, alignedWindow,
      World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
      Storage.State.touch, stored, logs, storeOverlay, cover, overlay, modulus, action, query,
      $[$rules:ident],*]
   simp (config := {implicitDefEqProofs := false, maxSteps := 300000}) [transition, fromWords, action, query, Header.layout, Atom.decode, Field.layout, Field.decode, Surface.message,
       applyArgs, List.range_succ, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind, -Nat.reducePow,
       $[$rules:ident],*] at hp
   subst prog

   all_goals sequence_simp [bound,bounds,history,$[$rules:ident],*]
   all_goals finish_sequence))

macro "replay_sequence" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat' apply addWrite
   all_goals first | exact True.intro | one_sequence [$[$rules:ident],*]))

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
