import amm.EndToEnd
namespace AMM.V1
open Dispatch (M)
open UniswapV1.Field
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

-- An explicit token model for the ETH -> token direction. The sender is a
-- separate account. There is no fee, no callback and no failed transfer
-- when funded. Only the pool's reserves, LP supply and returned event are read.
structure Fill where
  pool : UniswapV1.Pool
  amount : Nat
  logs : List Log

def settleWithToken (e : Frame) (s : Store) (y : Nat) : Result → Option Fill
  | .call msg resume =>
    match msg.selector, msg.args with
    | some 0xa9059cbb, [recipient,q] =>
      if msg.target = s 6 ∧ msg.value = 0 ∧ msg.static = false ∧ recipient = e.caller ∧ recipient ≠ e.self ∧ q ≤ y then
        match resume ⟨true,1,s⟩ with
        | .ok t [v] logs => some ⟨market e.eth (y-q) (t 3),v,logs⟩
        | _ => none
      else none
    | _, _ => none
  | _ => none

structure Purchase (e : Frame) (s : Store) (x y : Nat) : Prop where
  method : accepts ABI.V1.ethToTokenSwapInput e.d
  live : e.time ≤ e.d.load 36
  nonstatic : e.static = false
  separate : e.caller ≠ e.self
  limit : 0 < e.d.load 4
  token : ReservesAt e s y
  payment : 0 < e.d.value
  eth : 0 < x
  tokens : 0 < y
  credit : e.eth = x + e.d.value
  sum : x*1000+e.d.value*997 < M
  prod : e.d.value*997*y < M

theorem settlement (e : Frame) (s m : Store) (x y : Nat) (h : Purchase e s x y) :
    ∃ q, UniswapV1.exactInput (market x y (s 3)) e.d.value q ∧
    settleWithToken e s y (executeCall e s m) =
      if q < e.d.load 4 then none else
        some ⟨settled (market x y (s 3)) e.d.value q,q,
          [⟨[code.buyTopic,e.caller,e.d.value,q],[]⟩]⟩ := by
  obtain ⟨q,exec,price,_⟩ := buyInput e s m x y h.method h.live h.nonstatic h.limit h.token
    h.payment h.eth h.tokens h.credit h.sum h.prod
  refine ⟨q,price,?_⟩
  have enough : q ≤ y := price.2.1
  have st : market e.eth (y-q) (s 3) = settled (market x y (s 3)) e.d.value q := by
    funext k
    cases k <;> simp [settled,market,h.credit]
  rw [exec,delivery]
  split
  · rfl
  · simp [settleWithToken,h.separate,enough,st]

-- Only successful executions extend this history. The link between states
-- comes from running the token model on the bytecode call and its continuation.
inductive History : UniswapV1.Pool → UniswapV1.Pool → Prop
  | start (p) : History p p
  | buy {p : UniswapV1.Pool} {e : Frame} {s m : Store} {x y : Nat} {r : Fill}
      (prior : History p (market x y (s 3))) (admitted : Purchase e s x y)
      (executed : settleWithToken e s y (executeCall e s m) = some r) : History p r.pool

theorem history {p t : UniswapV1.Pool} (h : History p t) :
    p shares = t shares ∧ p input * p output ≤ t input * t output := by
  induction h with
  | start => exact ⟨rfl,Nat.le_refl _⟩
  | @buy e s m x y r _ admitted executed ih =>
    obtain ⟨q,price,run⟩ := settlement e s m x y admitted
    rw [run] at executed
    split at executed
    · contradiction
    · cases executed
      exact ⟨ih.1,Nat.le_trans ih.2 price.2.2⟩
#print axioms settlement
#print axioms history
end AMM.V1
