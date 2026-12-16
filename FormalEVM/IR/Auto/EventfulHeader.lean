import FormalEVM.IR.Auto.Eventful
import FormalEVM.IR.Auto.Narrow

/-! Eventful local methods whose successful return is fixed by their ABI. -/
namespace FormalEVM.IR.Auto.FrameProof.Eventful
open EVM DSL.Fixed

variable {σ : Type}

/-- The same local postcondition covers void actions and a true acknowledgement.
The false case is definitionally equal to `Agrees`. -/
def WithAck (ack : Bool) (events : List Event) (encode : σ → List Nat)
    (d : Endpoint σ) (a : σ) (ctx : Context) (i : Input) (s : Storage.State) : LocalPost :=
  fun rev t =>
    let out := d.admit a ctx (Surface.params d.header i)
    if rev then t = s ∧ out = .fail
    else ∃ b logs, out = .done {state := b, values := if ack then [1] else [], logs} ∧
      logs.all (legal events) = true ∧ t.logs = s.logs ++ logs.map (encodeLog ctx.self) ∧
      t.current = overlay (encode b) s.current

/-- `WidthGuard.LinkedHeader` checks the output shape and binds the same flag
to the bytecode suffix, so the return convention cannot be chosen by a witness. -/
abbrev WithReply (events : List Event) (encode : σ → List Nat) (d : Endpoint σ) :=
  WithAck (WidthGuard.acknowledges d.header) events encode d

end FormalEVM.IR.Auto.FrameProof.Eventful
