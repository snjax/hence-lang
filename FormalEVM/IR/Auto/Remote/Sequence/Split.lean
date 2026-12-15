import FormalEVM.IR.Auto.Remote.Sequence.Trace

/-! Reduce machine segments independently of the DSL continuations. Reads
    and accepted acknowledgments replace only the first memory word. The
    unchanged suffix is a machine fact, independent of the next request. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed World.Execution
set_option maxHeartbeats 500000

variable {σ : Type}
private abbrev Prog (σ : Type) := DSL.Fixed.Flow (Result σ)

def asks (ret : StaticRead.Resume) (xs ws : List Nat)
    (tail : Nat → (Nat → Bool) → Prog σ → Prop) : Prog σ → Prop
  | .call req resume =>
    let rest := xs.drop (5 + (ret.rest []).length)
    let scratch := ws.drop (req.args.length+1)
    readOK req ∧ xs = argsFor req ret rest ∧ ws = Token.words req scratch ∧ rest.length ≤ 1017 ∧
    resume .reverted = .fail ∧ resume .malformed = .fail ∧
    ∀ n, n < 2^256 → ∀ warm, tail n warm (resume (.returned [n]))
  | _ => False

def sends (mode : AbiCall.Ack) (ret : Nat) (xs ws : List Nat)
    (tail : Nat → Nat → (Nat → Bool) → Int → List Storage.Log → Prog σ → Prop) : Prog σ → Prop
  | .call req resume =>
    let rest := xs.drop mode.consumed
    let scratch := ws.drop (req.args.length+1)
    Token.valid req = true ∧ xs = Token.stack req mode ret rest ∧ ws = Token.words req scratch ∧
      (mode.rest req.target ret rest).length ≤ 1017 ∧
      resume = Token.resume mode.compat (resume (.returned [1])) ∧
      ∀ clk first warm refund events, tail clk first warm refund events (resume (.returned [1]))
  | _ => False

variable {ret d : Nat} {xs ws : List Nat} {tail : Trace} {e : Storage.Env} {i : Input}
    {t : Storage.State} {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ}
    {data : Nat → Nat} {prog : Prog σ} {mode : AbiCall.Ack}

theorem askStep :
    Trace.eval data i e clock logs Q (.invoke d ret tail) xs t ws prog =
      (t.logs = logs ∧ asks (.jump ret) xs ws (fun n warm k =>
        tail.eval data i e clock logs Q (n::xs.drop 6) {t with warm} (n::ws.tail) k) prog) := by
  cases prog <;> simp only [Trace.eval,asks,StaticRead.Resume.rest,List.length_cons,List.length_nil,Nat.reduceAdd,and_false]
  next req resume =>
    apply congrArg (And _)
    apply congrArg (And _)
    apply congrArg (And _)
    apply propext
    refine and_congr_right fun mem => ?_
    have eq : ws.tail = req.args ++ ws.drop (req.args.length+1) := congrArg List.tail mem
    rw [eq]

theorem directStep :
    Trace.eval data i e clock logs Q (.direct d tail) xs t ws prog =
      (t.logs = logs ∧ asks (.direct 0 false) xs ws (fun n warm k =>
        tail.eval data i e clock logs Q (xs.drop 5) {t with warm} (n::ws.tail) k) prog) := by
  cases prog <;> simp only [Trace.eval,asks,StaticRead.Resume.rest,List.length_nil,Nat.reduceAdd,and_false]
  next req resume =>
    apply congrArg (And _)
    apply congrArg (And _)
    apply congrArg (And _)
    apply propext
    refine and_congr_right fun mem => ?_
    have eq : ws.tail = req.args ++ ws.drop (req.args.length+1) := congrArg List.tail mem
    rw [eq]

theorem sendStep :
    Trace.eval data i e clock logs Q (.move mode d ret tail) xs t ws prog =
      (t.logs = logs ∧ sends mode ret xs ws (fun clk v warm refund events k =>
        tail.eval data i e clk events Q (xs.drop mode.consumed)
          {t with warm,refund,logs:=events} (v::ws.tail) k) prog) := by
  cases prog <;> simp only [Trace.eval,sends,and_false]
  next req resume =>
    apply congrArg (And _)
    apply congrArg (And _)
    apply congrArg (And _)
    apply propext
    refine and_congr_right fun mem => ?_
    have eq : ws.tail = req.args ++ ws.drop (req.args.length+1) := congrArg List.tail mem
    rw [eq]

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
