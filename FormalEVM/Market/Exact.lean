import FormalEVM.Market.Exact.Common
import FormalEVM.Market.Liquidity.Calls

/-! Costed composition of market blocks. A continuation receives the
    process produced by the real child evaluation, including its journal,
    observation list and gas, only after the ABI reply has been accepted. -/
namespace FormalEVM.Market.Exact
open World World.Execution
set_option maxRecDepth 48000
set_option maxHeartbeats 450000

variable {p q : Process} {gas : Nat} {j : State} {out : Option Outcome}
    {asset : Address} {ret : Nat} {r : Transfer.Request} {tail : List Nat}

def token (j : State) (p : Process) (asset : Address) (r : Transfer.Request)
    (ret : Nat) (tail : List Nat) (k : Process → Option Outcome) :=
  let q := Token.ready p asset r ret tail
  if p.env.gas < Token.cost p r then some (⟨j,.exception,0,p.observations⟩ : Outcome)
  else if q.env.gas < Transfer.fee q asset then some ⟨j,.exception,0,q.observations⟩
  else if q.journal.depth+1 > 1024 then Gate.rejected j (Transfer.declined q asset r (ret::tail)) 46
  else (run (Transfer.entry q asset) (Transfer.child q asset r)).bind fun a =>
    let fin := Transfer.finish q asset r (ret::tail) a
    if Wire.decode .bool a.exit = .value 1 then
      low j fin 49 (k (Token.resumed p asset r ret tail a))
    else Gate.rejected j fin 46

theorem call (h : Liquidity.Prepared p asset r ret tail) (j : State) (k : Process → Option Outcome)
    (cont : ∀ a, Liquidity.Answered p asset r ret tail a → Wire.decode .bool a.exit = .value 1 →
      let q := Token.resumed p asset r ret tail a
      eval j q = k q) : eval j p = token j p asset r ret tail k := by
  rw [h.eval]
  unfold Liquidity.invokeToken token
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  apply bind
  intro a ran
  dsimp only [Gate.settle,decide_eq_true_eq]
  by_cases ok : Wire.decode .bool a.exit = .value 1
  · simp only [ok,↓reduceIte]
    exact congrArg (low j _ 49) (cont a ran ok)
  · simp only [ok,↓reduceIte]; rfl

end FormalEVM.Market.Exact
