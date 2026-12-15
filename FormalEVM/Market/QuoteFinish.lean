import FormalEVM.Market.Layout
import FormalEVM.Market.QuotePrice
import FormalEVM.Market.QueryReturn

namespace FormalEVM.Market.Quote
open World World.Execution
open DSL.Exchange (Direction Exact ordered)
open Exchange.Answer (answer discharge)
set_option maxRecDepth 32000
set_option maxHeartbeats 650000
variable {p q : Process} {a : Outcome} {token : Address} {n : Nat} {d : Direction} {e : Exact}

def returnFee (e : Exact) : Option DSL.Result → Nat
  | none => 32
  | some r => 38 + priceFee e r

theorem returnBound (e : Exact) (r : Option DSL.Result) : returnFee e r ≤ 206 := by
  cases r with
  | none => exact Nat.le_of_ble_eq_true rfl
  | some r => exact Nat.add_le_add_left (priceBound e r) 38

theorem answerRead (d : Direction) (e : Exact) (eth n : Nat) (ex : Exit) :
    answer d e eth n ex = (PeerCall.result ex).map (fun x => ordered d e eth x n) := by
  rw [Exchange.Answer.answer_eq,PeerCall.result_eq]
  split <;> rfl

private theorem finishBack {j : State} {ret cost : Nat} {xs : List Nat} {ex : Exit}
    (ran : eval j (Gate.back q ret xs 38) =
      Gate.finalResult j (Gate.back q ret xs 38) cost q.journal ex) :
    Gate.settle j q ret xs true 27 11 =
      Gate.finalResult j q (38+cost) q.journal ex := by
  change (if q.env.gas < 38 then some ⟨j,.exception,0,q.observations⟩
    else eval j (Gate.back q ret xs 38)) = _
  rw [ran]
  have gas : (Gate.back q ret xs 38).env.gas = q.env.gas - 38 := rfl
  have seen : (Gate.back q ret xs 38).observations = q.observations := rfl
  simp only [Gate.finalResult,gas,seen,Nat.sub_sub]
  split
  · rw [ite_eq_left (by omega)]
  next h => simp only [show q.env.gas - 38 < cost ↔ q.env.gas < 38+cost by omega]

private theorem atPrice {b : EVM.Frame} {x : Nat} (pc : b.pc = landing d e)
    (stack : b.stack = [x,Layout.reply]) : b = ⟨landing d e,[x,Layout.reply],b.memory⟩ := by
  cases b
  simp_all

/-- A short, refused or reverted reply never reaches the price calculation.
    A valid word follows the exact execution price and gas schedule. -/
theorem finishCall (img : image p = code) (empty : p.cpu.memory = [])
    (eth : p.journal.ledger.balance p.env.owner < EVM.modulus)
    (word : n < EVM.modulus) (pos : 0 < n)
    (ran : run (Query.entry p token) (Query.child p token) = some a)
    (d : Direction) (e : Exact) (j : State) :
    let q := Query.finish p token n (landing d e) [Layout.reply] a
    let out := answer d e (p.journal.ledger.balance p.env.owner) n a.exit
    Gate.settle j q (landing d e) [n,Layout.reply] (PeerCall.result a.exit).isSome 27 11 =
      Gate.finalResult j q (returnFee e out) q.journal (discharge out) := by
  dsimp only
  rw [answerRead]
  cases ok : PeerCall.result a.exit with
  | none => rfl
  | some r =>
    have h := Query.preserved ran ok n (landing d e) [Layout.reply]
    have size := h.size (by rw [empty]; decide)
    have fit := h.balance.symm ▸ eth
    have price := priceReturn d e (h.image.trans img) (atPrice h.pc h.stack)
      (by rw [size]; decide) r h.mload fit word pos j
    rw [h.balance] at price
    exact finishBack (q:=Query.finish p token n (landing d e) [Layout.reply] a)
      (ret:=landing d e) (xs:=[n,Layout.reply]) price

end FormalEVM.Market.Quote
