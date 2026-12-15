import FormalEVM.IR.Auto.EventReplay
import FormalEVM.IR.Auto.QueryLink

/-! First replay the concrete operations, then discharge each callee exit
against its Option-valued mathematical model. Both the value and refusal
flow into the surrounding DSL action. -/
namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed

@[simp] theorem lift_some {α} (x : α) :
    (liftM (some x) : DSL.Fixed.Flow α) = .done x := rfl

@[simp] theorem lift_none {α} :
    (liftM none : DSL.Fixed.Flow α) = .fail := rfl

macro "replay_queries" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
    apply addWrite
    · intro j f a s ready
      obtain ⟨fits,bounds⟩ := ready
      rw [expand fits]
      try simp only [Nat.reducePow, modulus, $[$rules:ident],*] at bounds
      simp (config := { contextual := true }) [Query.Trace.eval, WP.Op.exec,
        Query.Agrees, World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
        Storage.State.touch, Atom.accepts, Field.layout,
        Endpoint.admit, query, Header.accepts, Header.layout, DSL.Fixed.accepts,
        applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
        Surface.params, Surface.message, overlay, modulus, Kernel.eval, $[$rules:ident],*]
      finish_events
      -- Both the footprint and ABI result may depend on the chosen exit.
      -- Use the branch conditions and the bounds on the loaded words.
      all_goals try simp (disch := omega) [ite_eq_left, ite_eq_right,
        Storage.State.touch, DSL.Fixed.Flow.bind]
      all_goals first | assumption | omega
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof
