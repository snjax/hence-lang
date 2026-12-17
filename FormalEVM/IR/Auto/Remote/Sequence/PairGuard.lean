import FormalEVM.IR.Auto.Remote.Sequence.Linear
import FormalEVM.LP.Layout

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed

/-- Read a delegated pair from the physical slot. The two scratch words and
    warmed key are retained for the entire continuation (including reverts).
    The subsequent link with the model still requires a separated live key. -/
theorem pairRead {σ : Type} {data : Nat → Nat} {i : Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
    {s : Storage.State} {tail : Trace} {prog : DSL.Fixed.Flow (Result σ)}
    {xs : List Nat} {offset : Nat} (room : xs.length + 3 ≤ 1024) :
    Trace.eval data i e clock logs Q
      (.op (.next (.push 1 offset)) (.op (.next .input) (.op (.next .zero)
      (.word 0 (.op (.next .caller) (.op (.next (.push 1 32)) (.word 1
      (.op (.next (.push 1 64)) (.op (.next .zero) (.op .hashPair
      (.op (.next (.push 1 1)) (.op (.next (.push 1 161)) (.shl (.op .bor
      (.op (.next .load) tail))))))))))))))) xs s [] prog ↔
    let key := LP.limit (data offset) e.caller
    tail.eval data i e clock logs Q (s.current key::xs) (s.touch key)
      [data offset, e.caller] prog := by
  have a : xs.length + 2 ≤ 1024 := by omega
  have b : xs.length + 1 ≤ 1024 := by omega
  have c : xs.length ≤ 1024 := by omega
  have d : xs.length < 1024 := by omega
  have h : xs.length + 1 < 1024 := by omega
  simp [Trace.eval, safeOp, EmitOp.eval, WP.Op.exec, Sparse.put, Sparse.extend, List.set, LP.limit, room, a, b, c, d, h, modulus]

/-- A common allowance guard. Keep the successful continuation arbitrary.
    On denial both ABI representability and the full returned bytes are required. -/
theorem pairGuard {σ : Type} {data : Nat → Nat} {i : Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
    {s : Storage.State} {tail : Trace} {k : Unit → DSL.Fixed.Flow (Result σ)}
    {owner amount dest dw tag width available : Nat} {decl : ErrorDecl}
    (actual : s.current (LP.limit (data owner) e.caller) = available)
    (jump : 1 ≤ dw ∧ dw ≤ 32) (shape : 1 ≤ width ∧ width ≤ 32) (sig : tag = decl.selector)
    (fit : ¬ data amount ≤ available → decl.accepts [e.caller, available, data amount] = true)
    (next : data amount ≤ available →
      tail.eval data i e clock logs Q [available] (s.touch (LP.limit (data owner) e.caller))
        [data owner,e.caller] (k ())) :
    Trace.eval data i e clock logs Q
      (.op (.next (.push 1 owner)) (.op (.next .input) (.op (.next .zero)
      (.word 0 (.op (.next .caller) (.op (.next (.push 1 32)) (.word 1
      (.op (.next (.push 1 64)) (.op (.next .zero) (.op .hashPair
      (.op (.next (.push 1 1)) (.op (.next (.push 1 161)) (.shl (.op .bor
      (.op (.next .load)
      (.op (.dup 1) (.op (.next (.push 1 amount)) (.op (.next .input)
      (.op (.next (.binary .gt)) (.op (.next (.push dw dest)) (.branch dest tail
      (.op (.next .label) (.op (.next (.push width tag)) (.op (.next .zero)
      (.word 0 (.op (.next .caller) (.op (.next (.push 1 32)) (.word 1
      (.op (.next (.push 1 64)) (.word 2 (.op (.next (.push 1 amount))
      (.op (.next .input) (.op (.next (.push 1 96)) (.word 3 (.op (.next (.push 1 100))
      (.op (.next (.push 1 28)) .reason))))))))))))))))))))))))))))))))))))
      [] s [] ((requireOr (data amount ≤ available) decl [e.caller, available, data amount]).bind k) := by
  rw [pairRead (room := by decide)]
  simp only [actual]
  by_cases enough : data amount ≤ available
  · simp only [requireOr, enough, ite_true, DSL.Fixed.Flow.bind]
    sequence_machine [enough, jump]
    simpa [Storage.State.touch] using next enough
  · have ok := fit enough
    simp only [requireOr, enough, ite_false, dite_eq_left ok, DSL.Fixed.Flow.bind]
    sequence_machine [enough, jump, shape, sig, reasonData, Reason.encode, payload]
    rfl

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
