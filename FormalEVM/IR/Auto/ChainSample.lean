import FormalEVM.IR.Auto.Chain

/-! Concrete replay of a closed chain using the exact arithmetic and
kernel preconditions from Chain.eval. Every intermediate result is
computed by kernel reduction, including the stacked return addresses. -/
namespace FormalEVM.IR.Auto.FrameProof
open Checked

variable {xs : List Nat} {n d b : Nat} {ops : List Op} {t : Chain}
    {k : Kernel} {result : Option Nat}

theorem Chain.goSample
    (bounds : xs.length = n ∧ n ≤ 21 ∧ 25 ≤ b)
    (valid : ((Ops.run ops xs).getD []).head? = some d)
    (width : ((Ops.run ops xs).getD []).tail.length ≤ 21)
    (next : t.eval result ((Ops.run ops xs).getD []).tail b) :
    (Chain.go n d ops t).eval result xs b := by
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, ?_, ?_⟩
  · intro h
    simp [h] at valid
  · intro ys h _
    rw [h] at valid width next
    cases ys with
    | nil => contradiction
    | cons v vs =>
      have eq : v = d := by simpa using valid
      exact ⟨vs, by rw [eq], width, next⟩

theorem Chain.callSample
    (bounds : xs = xs.take k.arity ++ d::xs.drop (k.arity+1) ∧
      (xs.take k.arity).length = k.arity ∧
      (xs.drop (k.arity+1)).length + 1 + k.reserve ≤ b)
    (domain : k.accepts (xs.take k.arity))
    (ok : (k.apply (xs.take k.arity)).isSome = true)
    (next : t.eval result ((k.apply (xs.take k.arity)).getD 0::xs.drop (k.arity+1)) b) :
    (Chain.call k d t).eval result xs b := by
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, domain, ?_, ?_⟩
  · intro h
    simp [h] at ok
  · intro v h _
    rw [h] at next
    exact next

theorem Chain.exitSample
    (bounds : xs.length = n ∧ n ≤ 21 ∧ 25 ≤ b)
    (out : Ops.run ops xs = (do let y ← result; return [y])) :
    (Chain.exit n ops).eval result xs b :=
  ⟨bounds.1, bounds.2.1, bounds.2.2, out⟩

theorem Chain.goFailed
    (bounds : xs.length = n ∧ n ≤ 21 ∧ 25 ≤ b)
    (failed : Ops.run ops xs = none) :
    (Chain.go n d ops t).eval none xs b := by
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, fun _ => rfl, ?_⟩
  intro ys ran
  simp [failed] at ran

theorem Chain.callFailed
    (bounds : xs = xs.take k.arity ++ d::xs.drop (k.arity+1) ∧
      (xs.take k.arity).length = k.arity ∧
      (xs.drop (k.arity+1)).length + 1 + k.reserve ≤ b)
    (domain : k.accepts (xs.take k.arity))
    (failed : k.apply (xs.take k.arity) = none) :
    (Chain.call k d t).eval none xs b := by
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, domain, fun _ => rfl, ?_⟩
  intro v ran
  simp [failed] at ran

end FormalEVM.IR.Auto.FrameProof

/-- Discharge a closed sample using the locations and ops already present
in the lifted chain. Unfold the chain before calling this tactic. -/
macro "replay_chain_sample" : tactic =>
  `(tactic| (
    repeat first
      | (with_reducible apply FormalEVM.IR.Auto.FrameProof.Chain.goFailed
         · decide +kernel
         · decide +kernel)
      | (with_reducible apply FormalEVM.IR.Auto.FrameProof.Chain.callFailed
         · decide +kernel
         · first | exact True.intro | decide +kernel
         · decide +kernel)
      | (with_reducible apply FormalEVM.IR.Auto.FrameProof.Chain.goSample
         · decide +kernel
         · decide +kernel
         · decide +kernel)
      | (with_reducible apply FormalEVM.IR.Auto.FrameProof.Chain.callSample
         · decide +kernel
         · first | exact True.intro | decide +kernel
         · decide +kernel)
    all_goals (apply FormalEVM.IR.Auto.FrameProof.Chain.exitSample <;> decide +kernel)))
