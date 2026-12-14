import FormalEVM.IR.Auto.Remote.Trace

/-! Reduce local opcode traces before expanding the DSL. The continuation
    consumes actual return data while retaining every untouched scratch word. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 500000

variable {σ : Type}
private abbrev Prog (σ : Type) := DSL.Fixed.Flow (Result σ)

def asks (ret : Nat) (xs ws : List Nat)
    (tail : Nat → (Nat → Bool) → Prog σ → Prop) : Prog σ → Prop
  | .call req resume =>
    let rest := xs.drop 6
    let scratch := ws.drop (req.args.length+1)
    readOK req ∧ xs = operands req ret rest ∧ ws = encoded req ++ scratch ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm, tail n warm (resume (.returned [n]))
  | _ => False

variable {ret d : Nat} {xs ws : List Nat} {tail : Trace} {e : Storage.Env} {i : Input}
    {t : Storage.State} {clock : Nat} {held : Bool} {Q : Postcondition σ}
    {data : Nat → Nat} {prog : Prog σ}

theorem askStep :
    Trace.eval data i e clock held Q (.invoke d ret tail) xs t ws prog =
      asks ret xs ws (fun n warm k =>
        tail.eval data i e clock held Q (n::xs.drop 6) {t with warm} (n::ws.tail) k) prog := by
  cases prog <;> simp only [Trace.eval,asks]
  next req resume =>
    apply congrArg (And _)
    apply congrArg (And _)
    apply propext
    refine and_congr_right fun mem => ?_
    have eq : ws.tail = req.args ++ ws.drop (req.args.length+1) := congrArg List.tail mem
    rw [eq]

end FormalEVM.IR.Auto.FrameProof.Remote
