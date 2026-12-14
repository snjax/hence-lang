import ir.Rules

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

-- Require exactly the guards that precede pricing. The continuation specifies
-- slippage, calls and logs for any quote satisfying the mathematical relation.
def gatePrice (enabled out : Bool) (a x y supply : Nat) (k : K) (r : Result) :=
  if enabled then PriceRule out a x y supply k r else r = .revert

theorem gated (enabled out : Bool) (a x y supply : Nat) (k : K) :
    gatePrice enabled out a x y supply k (if enabled then price out a x y k else .revert) := by
  cases enabled
  · rfl
  · exact priceRule out a x y supply k

variable (e : Frame) (s m : Store)

def liquid := decide (e.codeSize (s 6) ≠ 0 ∧ e.self ≠ s 6 ∧
  (e.balanceOf (s 6) e.self s).1 = true)
def reserve := (e.balanceOf (s 6) e.self s).2

theorem readBalance (k : K) :
    reserves e s k = if liquid e s then k (reserve e s) else .revert := by
  unfold liquid reserve reserves
  cases h : e.balanceOf (s 6) e.self s with
  | mk ok y =>
    cases ok <;> simp [reject,flag,branch]; split_ifs <;> simp_all

def destinationOK (gift : Bool) (off : Nat) :=
  if gift then decide (e.d.load off >>> 160 = 0 ∧ e.d.load off ≠ 0 ∧ e.self ≠ e.d.load off)
  else true

theorem giftTo (off : Nat) (k : K) :
    destination e off k = if destinationOK e true off then k (e.d.load off) else .revert := by
  simp [destination,destinationOK,reject,need,flag,branch]
  split_ifs <;> simp_all

def receiveTokens (dst minimum : Nat) (empty : Bool) (q : Nat) :=
  if minimum ≤ q then
    pay e s (s 6) dst q fun t =>
      purchase e t code.buyTopic e.d.value q (if empty then [] else [q])
  else .revert

def buyGate (gift empty : Bool) :=
  destinationOK e gift 68 && (empty || decide (e.time ≤ e.d.load 36)) &&
  decide (e.d.value ≠ 0) && (empty || decide (e.d.load 4 ≠ 0)) && liquid e s

theorem gateAnd (a b : Bool) (r : Result) :
    (if a then (if b then r else Result.revert) else .revert) =
    (if a && b then r else .revert) := by cases a <;> cases b <;> rfl

theorem gateNeed (n : Nat) (r : Result) :
    need n r = if decide (n ≠ 0) then r else .revert := by
  by_cases h : n = 0 <;> simp [need,flag,reject,branch,h]

theorem gateTime (u v : Nat) (r : Result) :
    reject (flag (v < u)) r = if decide (u ≤ v) then r else .revert := by
  rcases Nat.lt_or_ge v u with h | h
  · simp [flag,reject,branch,h,Nat.not_le.mpr h]
  · simp [flag,reject,branch,h,Nat.not_lt.mpr h]

theorem buyIn (gift empty : Bool) (x : Nat)
    (h : if empty then gift = false ∧ e.d.size = 0 else accepts (Direct.buyMethod gift false) e.d)
    (word : e.eth < M) (credit : e.eth = x + e.d.value) :
    gatePrice (buyGate e s gift empty) false e.d.value x (reserve e s) (s 3)
      (receiveTokens e s (Direct.target e gift 68) (if empty then 1 else e.d.load 4) empty)
      (invoke e s m) := by
  have before : sub e.eth e.d.value = x := by rw [subtract _ _ word (by omega),credit,Nat.add_sub_cancel]
  rw [callBound]
  refine Eq.mpr (congrArg (gatePrice _ _ _ _ _ _ _) ?_) (gated _ _ _ _ _ _ _)
  cases empty <;> cases gift
  case' false.false => rw [pc0_ethToTokenSwapInput e s m h]
  case' false.true => rw [pc0_ethToTokenTransferInput e s m h,giftTo]
  case' true.false => rw [pc0_receive e s m h.2]
  case true.true => simp at h
  all_goals
    simp only [buy,readBalance,before,input,gateTime,gateNeed,gateAnd,buyGate,Direct.target,
      Bool.and_assoc, Bool.false_eq_true, ↓reduceIte,Bool.true_or,Bool.false_or,
      Bool.and_true,Bool.true_and,show destinationOK e false 68 = true by rfl,
      show decide (e.time ≤ e.time) = true from decide_eq_true (Nat.le_refl _)]
    simp only [decide_eq_true_eq]
    rfl

def buyFinish (dst eth : Nat) :=
  let tokens := e.d.load 4
  let finish := fun a => pay e a (s 6) dst tokens fun t =>
    purchase e t code.buyTopic eth tokens [eth]
  if eth ≤ e.d.value then
    if e.d.value-eth = 0 then finish s else sendETH e s e.caller (e.d.value-eth) finish
  else .revert

theorem refund (dst q : Nat) (word : e.d.value < M) :
    let finish := fun a => pay e a (s 6) dst (e.d.load 4) fun t =>
      purchase e t code.buyTopic q (e.d.load 4) [q]
    reject (flag (e.d.value < q)) (branch (sub e.d.value q)
      (sendETH e s e.caller (sub e.d.value q) finish) (finish s)) = buyFinish e s dst q := by
  dsimp only
  rw [gateTime]
  by_cases h : q ≤ e.d.value
  · simp [buyFinish,h,subtract _ _ word h,branch]
  · simp [buyFinish,h]

theorem buyOut (gift : Bool) (x : Nat) (h : accepts (Direct.buyMethod gift true) e.d)
    (word : e.eth < M) (credit : e.eth = x+e.d.value) (wy : reserve e s < M) :
    gatePrice (buyGate e s gift false) true (e.d.load 4) x (reserve e s) (s 3)
      (buyFinish e s (Direct.target e gift 68)) (invoke e s m) := by
  have before : sub e.eth e.d.value = x := by rw [subtract _ _ word (by omega),credit,Nat.add_sub_cancel]
  have w : e.d.value < M := by omega
  rw [callBound]
  refine Eq.mpr (congrArg (gatePrice _ _ _ _ _ _ _) ?_) (gated _ _ _ _ _ _ _)
  cases gift
  case' false => rw [pc0_ethToTokenSwapOutput e s m h]
  case' true => rw [pc0_ethToTokenTransferOutput e s m h,giftTo]
  all_goals
    simp only [buyExact,readBalance,before,output _ _ _ _ wy,refund e s _ _ w,gateTime,gateNeed,
      gateAnd,buyGate,Direct.target,Bool.and_assoc,Bool.false_eq_true,↓reduceIte,Bool.false_or,
      Bool.true_and,show destinationOK e false 68 = true by rfl]
    simp [Bool.and_left_comm,Bool.and_assoc,Bool.and_comm]

def sellGate (gift : Bool) :=
  destinationOK e gift 100 && decide (e.d.value = 0) && decide (e.time ≤ e.d.load 68) &&
  decide (e.d.load 4 ≠ 0) && decide (e.d.load 36 ≠ 0) && liquid e s

def sellFinish (dst : Nat) (out : Bool) (q : Nat) :=
  let n := e.d.load 4
  let limit := e.d.load 36
  let tokens := if out then q else n
  let eth := if out then n else q
  let ok := if out then decide (q ≤ limit) else decide (limit ≤ q)
  if ok then
    sendETH e s dst eth fun a => deposit e a (s 6) tokens fun t =>
      purchase e t code.sellTopic tokens eth [q]
  else .revert

theorem nonpayable (r : Result) :
    reject e.d.value r = if decide (e.d.value = 0) then r else .revert := by
  simp [reject,branch]

theorem sellTrade (gift out : Bool) (h : accepts (Direct.sellMethod gift out) e.d)
    (word : e.eth < M) :
    gatePrice (sellGate e s gift) out (e.d.load 4) (reserve e s) e.eth (s 3)
      (sellFinish e s (Direct.target e gift 100) out) (invoke e s m) := by
  rw [callBound]
  refine Eq.mpr (congrArg (gatePrice _ _ _ _ _ _ _) ?_) (gated _ _ _ _ _ _ _)
  cases gift <;> cases out
  case' false.false => rw [pc0_tokenToEthSwapInput e s m h]
  case' false.true => rw [pc0_tokenToEthSwapOutput e s m h]
  case' true.false => rw [pc0_tokenToEthTransferInput e s m h,giftTo]
  case' true.true => rw [pc0_tokenToEthTransferOutput e s m h,giftTo]
  all_goals
    simp only [sell,readBalance,input,output _ _ _ _ word,gateTime,gateNeed,nonpayable,
      gateAnd,sellGate,Direct.target,Bool.and_assoc,Bool.false_eq_true,↓reduceIte,
      Bool.true_and,show destinationOK e false 100 = true by rfl]
    rfl
end IR.V1
