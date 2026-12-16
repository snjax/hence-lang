import FormalEVM.IR.Auto.ServiceTimedPath
import FormalEVM.IR.Auto.ServiceSwapGas
import FormalEVM.IR.Auto.ServiceAdmissionPath

/-! Lift a verified budget at a continuation to the initial frame. The gate
    costs 115 and its shared empty revert costs 5. A failed guard visits
    at most the paid prefix and cannot run the continuation. -/
namespace FormalEVM.IR.Auto.ServiceReplay.TimedPath
open EVM World.Execution ServiceSwapGas
open World hiding Bytes

variable {code : Bytes} {j : State} {f : World.Frame} {ok : Prop}
  {fee pc reject tail : Nat} {stack : List Nat} {c : Limits} {token : Address}

variable (path : TimedPath code (snapshot (start j f)) ⟨5,[],[]⟩ ok pc reject stack fee)
  (gate : Gate.Installed code reject) (img : j.ledger.code f.codeAt = code)
  (native : World.Calls.precompile f.codeAt = false)
  (follow : ok → ¬ Gate.locked j f.owner →
    Funded c token (atEntry j f fee pc stack) tail (eval j (atEntry j f fee pc stack)))

include path gate img native follow

/-- The continuation and the shared denial are mutually exclusive. -/
theorem fundedMax :
    Funded c token (start j f) (115 + fee + max 5 tail) (World.Execution.run j f) := by
  subst code
  by_cases busy : Gate.locked j f.owner
  · have refused : World.Execution.run j f = Gate.rejected j (start j f) 120 := by
      rw [gate.run_locked native busy]
      simp only [Gate.refusal,Gate.rejected,start]
      by_cases low : f.gas < 120 <;> simp [low]
    rw [refused]
    exact ServiceSwapGas.denied (by omega)
  have pre := Gate.Check.opened (p := start j f) gate.gate
    (by change (0:Nat) ≤ 1022; decide) (by simpa [Gate.locked,start] using busy)
  rw [World.Execution.run,native]
  simp only [Bool.false_eq_true,↓reduceIte]
  change Funded c token (start j f) _ (eval j (start j f))
  unfold TimedPath at path
  split at path
  next pass =>
    have trace : Gate.Linear (start j f) (115+fee) (atEntry j f fee pc stack) :=
      pre.trans (path (Gate.opened (start j f)) rfl rfl rfl)
    by_cases paid : 115+fee ≤ (start j f).env.gas
    · rw [trace.paid paid j]
      exact (follow pass busy).localStep (fee:=115+fee) trace.seen rfl
        (by rw [trace.gas]; omega) (by omega)
    rw [trace.low (Nat.lt_of_not_ge paid) j]
    exact stopped (.inr (by omega))
  next =>
    obtain ⟨g,le,xs,room,steps⟩ := path
    have trace := pre.trans (steps (Gate.opened (start j f)) rfl rfl rfl)
    rw [Gate.Deny.linear (q:=atEntry j f g reject xs) gate.deny trace rfl room j]
    exact ServiceSwapGas.denied (by omega)

/-- Additive form for callers combining independently priced stages. -/
theorem funded :
    Funded c token (start j f) (115 + fee + 5 + tail) (World.Execution.run j f) :=
  (fundedMax path gate img native follow).weaken (by omega)

end FormalEVM.IR.Auto.ServiceReplay.TimedPath
