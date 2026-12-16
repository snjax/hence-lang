import FormalEVM.IR.Auto.ServiceLiquidityFrame
import FormalEVM.IR.Auto.ServiceLiquidityGas

/-! A reserve read only requires a continuation on genuine decoded replies.
    The price and provisional update then depend on that same reply. -/
namespace FormalEVM.IR.Auto.ServiceLiquidityEntry
open EVM World.Execution ServiceSwapGas ServiceReplay ServiceLiquidityGas
open World hiding Bytes
open ServiceQuoteResult (Answer readReserve)
open ServiceQuotes (ChildBudget)
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 500000

variable {code : Bytes} {j : State} {p : Process} {token : Address} {c : Limits}
  {queryAt head tail : Nat} {site : ServiceReserve.Site}

def readBudget (c : Limits) (tail : Nat) := 122 + queryCost c tail

theorem fundRead
    (invoke : ∀ k, (∀ q n, Answer code p token queryAt site head [] q n → eval j q = k q n) →
      eval j p = readReserve j p token queryAt site head [] k)
    (post : ∀ q n, Answer code p token queryAt site head [] q n → Funded c token q tail (eval j q)) :
    Funded c token p (readBudget c tail) (eval j p) := by
  let k := fun q n => if Answer code p token queryAt site head [] q n then eval j q else none
  rw [invoke k (fun q n ok => (ite_eq_left ok).symm)]
  unfold readReserve readBudget
  dsimp only
  split
  · exact stopped (.inl (by assumption))
  let q := ServiceReserve.atQuery p queryAt site head []
  have time : q.env.gas = p.env.gas - 122 := by
    change p.env.gas - 105 - 17 = _
    omega
  refine timed (q:=q) ?_ rfl rfl time
  refine paidQuery ?_
  intro b
  unfold k
  split
  next yes => exact post _ _ yes
  · intro o bad; contradiction

def Branch.policy (c : Limits) (factory : ChildBudget) : Branch → Limits
  | .seed => ServicePeerGas.policy c factory
  | _ => c

def Method.ceiling (seed add remove : Nat) : Method → Nat
  | .issue => max seed add
  | .burn => remove

def Branch.price (seed add remove : Nat) : Branch → Nat
  | .seed => seed
  | .add => add
  | .remove => remove

theorem Method.covers (m : Method) (s : Storage.State) (seed add remove : Nat) :
    (m.branch s).price seed add remove ≤ m.ceiling seed add remove := by
  cases m
  · simp only [Method.branch, Method.ceiling]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  · exact Nat.le_refl _

end FormalEVM.IR.Auto.ServiceLiquidityEntry
