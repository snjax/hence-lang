import amm.Market
import amm.Verified

namespace AMM.V1
open Dispatch (M flag)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def market (x y supply : Nat) : UniswapV1.Pool
  | .input => x
  | .output => y
  | .shares => supply

structure ReservesAt (e : Frame) (s : Store) (y : Nat) : Prop where
  contract : e.codeSize (s 6) ≠ 0
  distinct : e.self ≠ s 6
  tokens : e.balanceOf (s 6) e.self s = (true,y)

theorem readReserves {e : Frame} {s : Store} {y : Nat} (h : ReservesAt e s y) (k : Nat → Result) :
    reserves e s k = k y := by
  simp [reserves, reject, branch, flag, h.contract, h.distinct, h.tokens]

theorem quoteInput (e : Frame) (s m : Store) (y : Nat)
    (h : accepts ABI.V1.getEthToTokenInputPrice e.d) (nv : e.d.value = 0)
    (tok : ReservesAt e s y) (ha : 0 < e.d.load 4) (hx : 0 < e.eth) (hy : 0 < y)
    (sum : e.eth*1000+e.d.load 4*997 < M) (prod : e.d.load 4*997*y < M) :
    ∃ q, executeCall e s m = .ok s [q] [] ∧
      UniswapV1.exactInput (market e.eth y (s 3)) (e.d.load 4) q := by
  refine ⟨Uni.exactIn _ _ _, ?_, inputSpec (market e.eth y (s 3)) _ hx⟩
  rw [pc0_getEthToTokenInputPrice e s m h,quote,readReserves tok]
  simp [reject,branch,flag,nv,ha.ne']
  exact lowerInput _ _ _ _ ha hx hy sum prod

theorem quoteOutput (e : Frame) (s m : Store) (y : Nat)
    (h : accepts ABI.V1.getEthToTokenOutputPrice e.d) (nv : e.d.value = 0)
    (tok : ReservesAt e s y) (ha : 0 < e.d.load 4) (hx : 0 < e.eth) (hy : e.d.load 4 < y)
    (word : y < M) (fit : (y-e.d.load 4)*997 < M) (prod : e.eth*e.d.load 4*1000 < M)
    (last : e.eth*e.d.load 4*1000/((y-e.d.load 4)*997)+1 < M) :
    ∃ q, executeCall e s m = .ok s [q] [] ∧
      UniswapV1.exactOutput (market e.eth y (s 3)) q (e.d.load 4) := by
  refine ⟨Uni.exactOut _ _ _, ?_, outputSpec (market e.eth y (s 3)) _ hy⟩
  rw [pc0_getEthToTokenOutputPrice e s m h,quote,readReserves tok]
  simp [reject,branch,flag,nv,ha.ne']
  exact lowerOutput _ _ _ _ ha hx hy word fit prod last

theorem reverseInput (e : Frame) (s m : Store) (y : Nat)
    (h : accepts ABI.V1.getTokenToEthInputPrice e.d) (nv : e.d.value = 0)
    (tok : ReservesAt e s y) (ha : 0 < e.d.load 4) (hx : 0 < y) (hy : 0 < e.eth)
    (sum : y*1000+e.d.load 4*997 < M) (prod : e.d.load 4*997*e.eth < M) :
    ∃ q, executeCall e s m = .ok s [q] [] ∧
      UniswapV1.exactInput (market y e.eth (s 3)) (e.d.load 4) q := by
  refine ⟨Uni.exactIn _ _ _, ?_, inputSpec (market y e.eth (s 3)) _ hx⟩
  rw [pc0_getTokenToEthInputPrice e s m h,quote,readReserves tok]
  simp [reject,branch,flag,nv,ha.ne']
  exact lowerInput _ _ _ _ ha hx hy sum prod

theorem reverseOutput (e : Frame) (s m : Store) (y : Nat)
    (h : accepts ABI.V1.getTokenToEthOutputPrice e.d) (nv : e.d.value = 0)
    (tok : ReservesAt e s y) (ha : 0 < e.d.load 4) (hx : 0 < y) (hy : e.d.load 4 < e.eth)
    (word : e.eth < M) (fit : (e.eth-e.d.load 4)*997 < M) (prod : y*e.d.load 4*1000 < M)
    (last : y*e.d.load 4*1000/((e.eth-e.d.load 4)*997)+1 < M) :
    ∃ q, executeCall e s m = .ok s [q] [] ∧
      UniswapV1.exactOutput (market y e.eth (s 3)) q (e.d.load 4) := by
  refine ⟨Uni.exactOut _ _ _, ?_, outputSpec (market y e.eth (s 3)) _ hy⟩
  rw [pc0_getTokenToEthOutputPrice e s m h,quote,readReserves tok]
  simp [reject,branch,flag,nv,ha.ne']
  exact lowerOutput _ _ _ _ ha hx hy word fit prod last

-- Specify the external obligation and every possible reply. No assumption that
-- an ERC-20 really moved q tokens follows from its boolean return value.
def delivery (e : Frame) (s : Store) (q : Nat) :=
  if q < e.d.load 4 then Result.revert else
  Result.call ⟨s,s 6,0,some 0xa9059cbb,[e.caller,q],false⟩ fun r =>
    if r.success then
      if r.output = 0 then .revert else
      .ok r.storage [q] [⟨[code.buyTopic,e.caller,e.d.value,q],[]⟩]
    else .revert

theorem buyInput (e : Frame) (s m : Store) (x y : Nat)
    (h : accepts ABI.V1.ethToTokenSwapInput e.d) (live : e.time ≤ e.d.load 36)
    (nonstatic : e.static = false) (limit : 0 < e.d.load 4)
    (tok : ReservesAt e s y) (ha : 0 < e.d.value) (hx : 0 < x) (hy : 0 < y)
    (credit : e.eth = x + e.d.value)
    (sum : x*1000+e.d.value*997 < M) (prod : e.d.value*997*y < M) :
    ∃ q, executeCall e s m = delivery e s q ∧
      UniswapV1.exactInput (market x y (s 3)) e.d.value q ∧
      ∃! t, Protocol.Equations (UniswapV1.swap e.d.value q) (market x y (s 3)) t := by
  let q := Uni.exactIn e.d.value x y
  have spec : UniswapV1.exactInput (market x y (s 3)) e.d.value q :=
    inputSpec (market x y (s 3)) _ hx
  refine ⟨q,?_,spec,settled _ _ _,(state ..).mpr ⟨spec.2.1,rfl⟩,fun _ ht => ((state ..).mp ht).2⟩
  have reserve : sub e.eth e.d.value = x := by
    unfold sub
    rw [credit,← Nat.add_assoc,Nat.add_sub_cancel,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  rw [pc0_ethToTokenSwapInput e s m h,buy,readReserves tok,reserve,lowerInput _ _ _ _ ha hx hy sum prod]
  simp [q,delivery,need,pay,externalCall,contractAt,call,purchase,write,reject,branch,flag,
    nonstatic, tok.contract, tok.distinct, ha.ne', limit.ne', Nat.not_lt.mpr live]
  split_ifs <;> first | rfl | omega
#print axioms quoteInput
#print axioms quoteOutput
#print axioms reverseInput
#print axioms reverseOutput
#print axioms buyInput
end AMM.V1
