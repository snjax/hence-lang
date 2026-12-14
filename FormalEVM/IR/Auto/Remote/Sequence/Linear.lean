import FormalEVM.IR.Auto.Remote.Sequence.Domain
import FormalEVM.IR.Auto.Remote.Linear

namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM DSL.Fixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 64000
theorem branchStep {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {time : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {no yes : Trace} {d k x : Nat}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)} :
    Trace.eval data i e time logs Q (.branch d no yes) (k::x::xs) t ws prog =
      if k = d ∧ xs.length ≤ 1024 then
        Trace.eval data i e time logs Q (if x = 0 then no else yes) xs t ws prog
      else False := by
  by_cases h : x = 0 <;> simp [Trace.eval,h]

variable {σ : Type} {data : Nat → Nat} {i : EVM.Input} {e : Storage.Env}
    {clock : Nat} {logs : List Storage.Log} {Q : Postcondition σ} {tail : Trace}
    {ws xs : List Nat} {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

theorem binEdge {op : DSL.Checked.Bin} {d x y : Nat} :
    Trace.eval data i e clock logs Q (.calc op d tail) (x::y::xs) t ws prog =
    edge (x < modulus ∧ y < modulus ∧ xs.length + 24 ≤ 1024) (op.eval x y)
      (fun z v => tail.eval data i e clock logs Q (z::xs) t ws v) prog := by
  simp only [Trace.eval,edge,Arithmetic.eval,and_assoc]

theorem kernelEdge {k : Kernel} {ret : Nat} :
    Trace.eval data i e clock logs Q (.kernel k ret tail) xs t ws prog =
    let args := xs.take k.arity
    let rest := xs.drop (k.arity + 1)
    edge (xs = args ++ ret::rest ∧ args.length = k.arity ∧ Checked.Words args ∧ k.accepts args ∧
      rest.length + k.reserve ≤ 1024) (k.apply args)
      (fun z v => tail.eval data i e clock logs Q (z::rest) t ws v) prog := by
  simp only [Trace.eval,edge,Kernel.eval,and_assoc]

theorem flagT : flag True = 1 := rfl
theorem flagF : flag False = 0 := rfl

theorem mulComm (x y : Nat) : DSL.Checked.mul x y = DSL.Checked.mul y x := by
  simp only [DSL.Checked.mul,Nat.mul_comm x y]

theorem pairedAsk {req : Request} {resume : Reply → DSL.Fixed.Flow (Result σ)}
    {ret : Nat} {k : Nat → (Nat → Bool) → DSL.Fixed.Flow (Result σ) → Prop}
    (ready : readOK req ∧ xs = operands req ret (xs.drop 6) ∧
      ws = Token.words req (ws.drop (req.args.length+1)) ∧ (xs.drop 6).length ≤ 1017)
    (reverted : resume .reverted = .fail)
    (bad : resume .malformed = .fail)
    (ok : ∀ n, n < 2^256 → ∀ warm, k n warm (resume (.returned [n]))) :
    asks ret xs ws k (.call req resume) := by
  exact ⟨ready.1, ready.2.1, ready.2.2.1, ready.2.2.2, reverted, bad, ok⟩

/-- The two sides independently construct the early return condition.
We split on the shared condition only once, after matching the word. -/
theorem branchInsist {p : Prop} [Decidable p] {yes no : Trace} {msg : String}
    {k : Unit → DSL.Fixed.Flow (Result σ)}
    (ok : yes.eval data i e clock logs Q xs t ws (k ()))
    (denied : no.eval data i e clock logs Q xs t ws (.reason msg)) :
    Trace.eval data i e clock logs Q (if p then yes else no) xs t ws
      ((DSL.Fixed.insist p msg).bind k) := by
  by_cases h : p <;> simp only [DSL.Fixed.insist,h,ite_true,ite_false,DSL.Fixed.Flow.bind] <;> assumption

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
