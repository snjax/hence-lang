import PoolMessage
import PoolSeedResult
import PoolSwap

/-! Whole-call agreement for the literal V1 and both ERC-20 runtimes.
    The only assumptions on token storage are the observable books, the
    reserves' backing and coverage of this sender's balance and approval. -/
namespace FormalEVM.Bridge.ERC20.Pool
open Ethereum (State)
open FormalEVM.EVM
open FormalEVM.V1 (code Decodes)
open Slots.Message (Request)
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {s t : State} {z a b : DSL.State} {ka kb : Token.Scope} {data : ByteArray}
  {q : Request} {out : Result}

theorem Classified.sound (h : Classified s (Slots.project s) z (.ok (.success t data)))
    (model : Agreement ka kb s z a b) (mounted : Mounted s)
    (left : Tracks ka (sender s)) (right : Tracks kb (sender s)) :
    (lock s).toNat = 0 ∧ ∃ m, Decodes m (Pure.input s) ∧
      (∀ k, Decodes k (Pure.input s) → k = m) ∧ Receipt ka kb s z a b m t data := by
  rcases h with ⟨_,deny⟩|⟨free,_,⟨_,bad⟩|⟨m,ok,unique,r⟩⟩
  · exact False.elim deny.impossible
  · exact False.elim bad.impossible
  refine ⟨free,m,ok,unique,?_⟩
  cases m with
  | seed => exact seed.sound r model mounted left right
  | reservesA => exact readOnly.sound (q:=.a) r model mounted ok
  | reservesB => exact readOnly.sound (q:=.b) r model mounted ok
  | totalShares => exact readOnly.sound (q:=.shares) r model mounted ok
  | balanceOf => exact readOnly.sound (q:=.units) r model mounted ok
  | swapA => exact trade.sound (d:=.aToB) (buy:=false) r model mounted left right
  | swapB => exact trade.sound (d:=.bToA) (buy:=false) r model mounted left right
  | buyA => exact trade.sound (d:=.bToA) (buy:=true) r model mounted left right
  | buyB => exact trade.sound (d:=.aToB) (buy:=true) r model mounted left right

def Outcome (ka kb : Token.Scope) (q : Request) (z a b : DSL.State) (out : Result) : Prop :=
  let s := q.start code
  match out with
  | .ok (.success t data) =>
    q.send = (t.accountMap,t.machineState.gasAvailable.toUInt256,t.substate,true,data) ∧
    (lock s).toNat = 0 ∧ ∃ m, Decodes m (Pure.input s) ∧
      (∀ k, Decodes k (Pure.input s) → k = m) ∧ Receipt ka kb s z a b m t data
  | .ok (.revert g _) => q.send = (q.accounts,g,q.journal,false,.empty)
  | .error _ => q.send = (q.accounts,⟨0⟩,q.journal,false,.empty)

/-- The success case relates actual nested messages, post-state storage and
    logs to all three DSL contracts. Failure rolls back the entire map and
    substate. The proof does not assume either child succeeds. -/
theorem ensemble (installed : Pure.Installed q.accounts q.target code)
    (small : q.raw.data.toList.length < modulus) (mounted : Mounted (q.start code))
    (model : Agreement ka kb (q.start code) z a b)
    (left : Tracks ka q.source.val) (right : Tracks kb q.source.val) :
    let s := q.start code
    let out := reference s (q.gas.toNat+1)
    Classified s (Slots.project s) z out ∧ Closed out ∧ q.xi code = exit out ∧
    Outcome ka kb q z a b out := by
  obtain ⟨ha,hb,_⟩ := model.valid.bounds
  obtain ⟨routes,closed,xi,send⟩ := message installed small mounted model.rep ha hb
  dsimp only
  refine ⟨routes,closed,xi,?_⟩
  generalize reference (q.start code) (q.gas.toNat+1) = out at routes closed send ⊢
  cases out with
  | error => exact send
  | ok r =>
    cases r with
    | success t data => exact ⟨send,routes.sound model mounted left right⟩
    | revert gas data =>
      change data = .empty at closed
      subst data
      exact send

end FormalEVM.Bridge.ERC20.Pool
