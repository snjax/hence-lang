import FormalEVM.IR.Auto.Chain

/-! One-sided diagnostics for a proposed pure chain. A counterexample can
rule out a claimed model, even after lifting all hints again. A matching
sample never certifies the model. In particular, the probe does not check
the code, stack budget or noncomputable caller obligations. -/
namespace FormalEVM.IR.Auto.FrameProof

open EVM Checked

inductive Probe where
  | unknown
  | failed
  | returned (value : Nat)
  deriving DecidableEq, Repr

def Probe.mismatch : Probe → Option Nat → Bool
  | .unknown, _ => false
  | .failed, result => result.isSome
  | .returned value, result => decide (result ≠ some value)

/-- Follow known stack arguments through each call. Only feed a continuation
when the premise of the corresponding universal quantifier of Chain.eval
holds. A missing destination or an out-of-range word is inconclusive. -/
def Chain.probe : Chain → List Nat → Probe
  | .go n dest ops rest, xs =>
    if xs.length ≠ n then .unknown else
    match Ops.run ops xs with
    | none => .failed
    | some ys =>
      if ys.head? = some dest ∧ ys.all (fun x => decide (x < modulus)) then
        rest.probe ys.tail
      else .unknown
  | .call k back rest, xs =>
    let args := xs.take k.arity
    let ctx := xs.drop (k.arity+1)
    if xs ≠ args ++ back::ctx then .unknown else
    match k.apply args with
    | none => .failed
    | some v => if v < modulus then rest.probe (v::ctx) else .unknown
  | .exit n ops, xs =>
    if xs.length ≠ n then .unknown else
    match Ops.run ops xs with
    | none => .failed
    | some [v] => .returned v
    | _ => .unknown

variable {tr : Chain} {r : Option Nat} {xs : List Nat} {budget : Nat}

theorem Chain.probe_sound (ok : tr.eval r xs budget) :
    (tr.probe xs).mismatch r = false := by
  induction tr generalizing xs with
  | go n dest ops rest ih =>
    obtain ⟨len, _, _, fail, cont⟩ := ok
    simp only [probe, len, ne_eq, not_true_eq_false, ↓reduceIte]
    cases ran : Ops.run ops xs with
    | none => simp [Probe.mismatch, fail ran]
    | some ys =>
      dsimp only
      split
      · rename_i live
        have words : Words ys := by simpa [Words] using live.2
        obtain ⟨zs, rfl, _, h⟩ := cont ys ran words
        exact ih h
      · rfl
  | call k back rest ih =>
    obtain ⟨stack, _, _, _, fail, cont⟩ := ok
    simp only [probe, ite_eq_right (not_not_intro stack)]
    cases ran : k.apply (xs.take k.arity) with
    | none => simp [Probe.mismatch, fail ran]
    | some v =>
      by_cases fit : v < modulus
      · simp [fit,ih (cont v ran fit)]
      · simp [fit,Probe.mismatch]
  | exit n ops =>
    obtain ⟨len, _, _, ran⟩ := ok
    cases r <;> simp [probe,len,ran,Probe.mismatch]

theorem Chain.counterexample (diff : (tr.probe xs).mismatch r = true) :
    ∀ b, ¬ tr.eval r xs b := by
  intro b ok
  rw [Chain.probe_sound ok] at diff
  contradiction

end FormalEVM.IR.Auto.FrameProof
