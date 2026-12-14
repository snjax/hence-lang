import FormalEVM.IR.Auto.Eventful
import FormalEVM.IR.Auto.ActionTable

namespace FormalEVM.IR.Auto.FrameProof
open EVM DSL.Fixed
set_option maxHeartbeats 1500000

def Eventful.succeeded {σ : Type} (events : List Event) (encode : σ → List Nat)
    (self : Nat) (s t : Storage.State) : DSL.Fixed.Flow (DSL.Fixed.Result σ) → Prop
  | .done r => r.values = [] ∧ r.logs.all (Eventful.legal events) = true ∧
    t.logs = s.logs ++ r.logs.map (Eventful.encodeLog self) ∧
    t.current = overlay (encode r.state) s.current
  | _ => False

theorem Eventful.accepted {σ : Type} {events : List Event} {encode : σ → List Nat}
    {d : Endpoint σ} {a : σ} {ctx : Context} {i : Input} {s t : Storage.State} :
    Eventful.Agrees events encode d a ctx i s false t ↔
      Eventful.succeeded events encode ctx.self s t (d.admit a ctx (Surface.params d.header i)) := by
  constructor
  · intro h
    obtain ⟨b,ls,eq,ok⟩ := h
    rw [eq]
    exact ⟨rfl,ok⟩
  · unfold Eventful.Agrees
    simp only [Bool.false_eq_true,↓reduceIte]
    cases d.admit a ctx (Surface.params d.header i) <;> try exact False.elim
    next r =>
      obtain ⟨b,vs,ls⟩ := r
      simp only [Eventful.succeeded]
      rintro ⟨rfl,h⟩
      exact ⟨b,ls,rfl,h⟩

/-- Discharge layout, ABI-width and overlay obligations, after symbolic simplification. -/
macro "finish_events" : tactic => `(tactic|
  (repeat' first | apply And.intro | intro
   all_goals first | decide +kernel | rfl |
    (repeat' first | rfl | apply And.intro | apply Bool.and_eq_true_iff.mpr | apply decide_eq_true | omega)))

macro "replay_events" "[" rules:ident,* "]" : tactic => `(tactic|
  (repeat
    apply addWrite
    · intro j f a s ready
      obtain ⟨fits,bounds⟩ := ready
      rw [expand fits]
      try simp only [$[$rules:ident],*] at bounds
      simp (config := { contextual := true }) [FrameProof.Flow.eval, WP.Op.exec,
        Emit.eval, Emit.evalFrom, EmitOp.eval, recordLog, Eventful.accepted, Eventful.reverted,
        Eventful.succeeded, Eventful.encodeLog, Eventful.legal, Eventful.select,
        World.Execution.context, Checked.Plain.word, Proof.xor_zero, Proof.flag_zero,
        Storage.State.touch, stored, logs, storeOverlay, cover, Nat.pos_iff_ne_zero, -Nat.not_lt, ← Nat.not_lt, -List.all_eq_true, Log.valid, Atom.accepts, Field.layout,
        Endpoint.admit, action, Header.accepts, Header.layout, DSL.Fixed.accepts,
        applyArgs, DSL.Fixed.require, Bind.bind, Pure.pure, DSL.Fixed.Flow.bind,
        Surface.params, Surface.message, overlay, $[$rules:ident],*]
      finish_events
   exact True.intro))

end FormalEVM.IR.Auto.FrameProof
