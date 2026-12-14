import FormalEVM.Market.Liquidity.Closing

namespace FormalEVM.Market.Liquidity
open World World.Execution
open DSL.Exchange.Full.Liquidity (Trace ask)
set_option maxHeartbeats 500000
set_option maxRecDepth 48000

abbrev Continue := Nat → Trace → Model

def asked (o : Origin) (target : Nat) (sig : DSL.Signature) (args : List Nat)
    (k : Continue) : Model := fun rs =>
  ask o.source rs [] target sig args (fun n more tr => k n tr more)

def traceFor (target : Nat) (sig : DSL.Signature) (args : List Nat) (n : Nat) : Trace :=
  [.call (.abi target 0 sig args .abi .closed) (.abi (.returned n))]

variable {o : Origin} {q : Process} {obs xs : List Observation} {target : Nat}
    {sig : DSL.Signature} {args : List Nat} {ex : Exit} {k : Continue}
    {a : Option Outcome}

theorem valueReply {d : Wire.Decoded} {n : Nat} :
    StaticRead.value d = some n ↔ d.reply = .returned n := by
  cases d <;> simp [StaticRead.value,Wire.Decoded.reply]

theorem Handles.asked (seen : Observed o (.abi target 0 sig args .abi .closed)
      (.abi (Wire.decode sig.output ex).reply) xs)
    (same : q.observations = obs ++ xs)
    (bad : StaticRead.value (Wire.decode sig.output ex) = none → ∃ cost, a = Gate.rejected o.entry q cost)
    (ok : ∀ n, StaticRead.value (Wire.decode sig.output ex) = some n →
      Handles o q.observations (traceFor target sig args n)
        (k n (traceFor target sig args n)) a) :
    Handles o obs [] (Liquidity.asked o target sig args k) a := by
  cases result : StaticRead.value (Wire.decode sig.output ex) with
  | none =>
    obtain ⟨cost,rfl⟩ := bad result
    apply Handles.answered (q:=q) seen same
    apply Handles.rejected
    cases d : Wire.decode sig.output ex <;> try rfl
    rw [d] at result
    contradiction
  | some n =>
    have ret := valueReply.mp result
    have fit := Wire.reply_fits ret
    rw [ret] at seen
    apply Handles.head (n:=k n (traceFor target sig args n)) seen
    · intro rs
      simp only [Liquidity.asked,ask,fit,↓reduceIte]; rfl
    rw [←same]
    exact ok n result

theorem Handles.depth {cost : Nat}
    (seen : Observed o (.abi target 0 sig args .abi .closed) (.abi .reverted) [])
    (same : q.observations = obs) :
    Handles o obs [] (Liquidity.asked o target sig args k) (Gate.rejected o.entry q cost) := by
  apply Handles.answered (q:=q) seen (by rw [List.append_nil];exact same)
  exact .rejected rfl

theorem Handles.back {tr : Trace} {m : Model} {ret guard jump : Nat} {tail : List Nat}
    (more : Checks o (Gate.back q ret tail (guard+jump)) tr m) :
    Handles o q.observations tr m (Gate.settle o.entry q ret tail true guard jump) := by
  simp only [Gate.settle,↓reduceIte]; split
  · exact .fault
  exact more

end FormalEVM.Market.Liquidity
