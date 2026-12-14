import ir.Routing
namespace IR.V1.Pair
open AMM AMM.V1
open Dispatch (M flag)
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000

-- Observe token amounts and the intermediate ETH transfer at actual CALL sites.
-- A failed or missing call does not witness a routed purchase.
def sent : Result → Option (Nat × Nat)
  | .call req resume =>
    match req.args, resume ⟨true,1,req.visible⟩ with
    | [_,_,sold], .call child _ => some (sold,child.value)
    | _,_ => none
  | _ => none

def delivered : Result → Option Nat
  | .call req resume =>
    match req.selector,req.args,resume ⟨true,1,req.visible⟩ with
    | some 0xa9059cbb, [_,bought], .ok _ _ _ => some bought
    | _,_,_ => none
  | _ => none

def paid : Result → Option (Nat × Nat)
  | .call req resume =>
    if req.selector = none then
      (delivered (resume ⟨true,0,req.visible⟩)).map (req.value,·)
    else (delivered (.call req resume)).map (0,·)
  | _ => none

def priceAt (out : Bool) (p : UniswapV1.Pool) (dx dy : Nat) :=
  if out then UniswapV1.exactOutput p dx dy else UniswapV1.exactInput p dx dy

variable (e : Frame) (s m : Store)

theorem sentForward (pool dst sold eth : Nat) (out : Bool)
    (ok : ReservesAt e s (reserve e s)) (live : e.static = false)
    (code : e.codeSize pool ≠ 0) (other : pool ≠ e.self) :
    sent (forward e s pool dst out sold eth) = some (sold,eth) := by
  simp [forward,deposit,externalCall,contractAt,need,reject,branch,flag,
    ok.distinct,ok.contract,code,other.symm,live,call,sent]

theorem firstPrice (factory gift out : Bool) (word : e.eth < M)
    (h : accepts (routeMethod factory gift out) e.d) (live : e.static = false)
    (code : e.codeSize (poolAt e s factory gift) ≠ 0) (sold eth : Nat)
    (ok : sent (invoke e s m) = some (sold,eth)) :
    priceAt out (market (reserve e s) e.eth (s 3)) sold eth ∧
    invoke e s m = forward e s (poolAt e s factory gift) (Direct.target e gift 132) out sold eth := by
  have go : invoke e s m ≠ .revert := by intro bad; rw [bad] at ok; contradiction
  obtain ⟨⟨_,a,_⟩,rule⟩ | ⟨_,bad⟩ := allRoutes e s m factory gift out word h
  case inr => contradiction
  unfold PriceRule at rule
  split at rule
  case isFalse => contradiction
  obtain ⟨q,rel,eq,_⟩ := rule
  cases out <;> simp only [continueRoute,Bool.false_eq_true,↓reduceIte] at eq
  all_goals
    split at eq
    case isFalse => contradiction
    rw [eq,sentForward _ _ _ _ _ _ _ a.toReservesAt live code a.notSelf] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨rel,eq⟩

theorem secondPrice (out : Bool) (x bought refundETH : Nat) (word : e.eth < M)
    (tokens : reserve e s < M) (credit : e.eth = x+e.d.value)
    (h : accepts (Direct.buyMethod true out) e.d) (live : e.static = false)
    (res : ReservesAt e s (reserve e s))
    (ok : paid (invoke e s m) = some (refundETH,bought)) :
    refundETH ≤ e.d.value ∧ priceAt out (market x (reserve e s) (s 3)) (e.d.value-refundETH) bought := by
  have go : invoke e s m ≠ .revert := by intro bad; rw [bad] at ok; contradiction
  cases out
  case' false => have rule := buyIn e s m true false x h word credit
  case' true => have rule := buyOut e s m true x h word credit tokens
  all_goals
    unfold gatePrice at rule
    split at rule
    case isFalse => contradiction
    unfold PriceRule at rule
    split at rule
    case isFalse => contradiction
    obtain ⟨q,rel,eq,_⟩ := rule
    rw [eq] at ok
  rotate_left
  · simp only [receiveTokens,Bool.false_eq_true,↓reduceIte] at ok
    split at ok
    case isFalse => contradiction
    simp [pay,externalCall,contractAt,need,reject,flag,branch,call,live,res.contract,
      res.distinct,paid,delivered,purchase,write] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨Nat.zero_le _,rel⟩
  · unfold buyFinish at ok
    dsimp only at ok
    split at ok
    case isFalse => contradiction
    split at ok
    all_goals
      simp [sendETH,pay,externalCall,contractAt,need,reject,flag,branch,call,live,res.contract,
        res.distinct,paid,delivered,purchase,write] at ok
      obtain ⟨rfl,rfl⟩ := ok
      refine ⟨by omega,?_⟩
      simp only [priceAt,relationAt,↓reduceIte] at rel ⊢
      convert rel using 1
      omega

-- The second frame must correspond to the actual forwarded selector, arguments
-- and value. The two interpreters share neither memory nor local storage.
structure Linked (child : Frame) (factory gift out : Bool) : Prop where
  caller : child.caller = e.self
  target : child.self = poolAt e s factory gift
  time : child.time = e.time
  selector : child.d.sig = (if out then 0x0b573638 else 0xad65d76d)
  size : child.d.size = 100
  amount : child.d.load 4 = e.d.load (if out then 4 else 36)
  deadline : child.d.load 36 = e.d.load 100
  recipient : child.d.load 68 = Direct.target e gift 132

theorem twoPools (child : Frame) (t mem : Store) (factory gift out : Bool)
    (h : accepts (routeMethod factory gift out) e.d)
    (inner : accepts (Direct.buyMethod true out) child.d)
    (frames : Linked e s child factory gift out)
    (live : e.static = false) (childLive : child.static = false)
    (code : e.codeSize child.self ≠ 0)
    (x sold bought change : Nat)
    (word : e.eth < M) (childWord : child.eth < M) (tokens : reserve child t < M)
    (credit : child.eth = x + child.d.value)
    (res : ReservesAt child t (reserve child t))
    (start : sent (invoke e s m) = some (sold,child.d.value))
    (finish : paid (invoke child t mem) = some (change,bought)) :
    invoke e s m = forward e s child.self (child.d.load 68) out sold child.d.value ∧
    priceAt out (market (reserve e s) e.eth (s 3)) sold child.d.value ∧
    change ≤ child.d.value ∧
    priceAt out (market x (reserve child t) (t 3)) (child.d.value-change) bought := by
  rw [frames.target] at code
  obtain ⟨price,outer⟩ := firstPrice e s m factory gift out word h live code sold _ start
  rw [frames.target,frames.recipient]
  exact ⟨outer,price,secondPrice child t mem out x bought change childWord tokens credit
    inner childLive res finish⟩
end IR.V1.Pair
