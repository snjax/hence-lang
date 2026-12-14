import amm.Total
import amm.History
namespace AMM.V1.Direct
open Dispatch (flag M)
open UniswapV1.Field
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

-- Ideal counterparty. Observe actual requests, including refunds. A successful
-- deposit presupposes an externally funded buyer with enough allowance.
def token (e : Frame) (s : Store) (dst x y : Nat) : Result → Option UniswapV1.Pool
  | .call req resume =>
    if req.target = s 6 ∧ req.value = 0 ∧ req.static = false then
      match resume ⟨true,1,s⟩ with
      | .ok t _ _ =>
        match req.selector, req.args with
        | some 0xa9059cbb, [a,n] =>
          if a = dst ∧ n ≤ y then some (market x (y-n) (t 3)) else none
        | some 0x23b872dd, [a,b,n] =>
          if a = e.caller ∧ b = e.self then some (market x (y+n) (t 3)) else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

def close (e : Frame) (s : Store) (dst y : Nat) (r : Result) :=
  match r with
  | .call req resume =>
    match req.selector with
    | none =>
      if req.target = (if e.d.value = 0 then dst else e.caller) ∧ req.static = false ∧ req.value ≤ e.eth ∧ req.args = [] then
        token e s dst (e.eth-req.value) y (resume ⟨true,0,s⟩)
      else none
    | some _ => token e s dst e.eth y r
  | _ => none

def buyMethod (gift out : Bool) :=
  if gift then (if out then ABI.V1.ethToTokenTransferOutput else ABI.V1.ethToTokenTransferInput)
  else if out then ABI.V1.ethToTokenSwapOutput else ABI.V1.ethToTokenSwapInput

def sellMethod (gift out : Bool) :=
  if gift then (if out then ABI.V1.tokenToEthTransferOutput else ABI.V1.tokenToEthTransferInput)
  else if out then ABI.V1.tokenToEthSwapOutput else ABI.V1.tokenToEthSwapInput

def target (e : Frame) (gift : Bool) (offset : Nat) := if gift then e.d.load offset else e.caller

structure Live (e : Frame) (s : Store) (y : Nat) (gift : Bool) (offset : Nat) : Prop where
  reserve : ReservesAt e s y
  nonstatic : e.static = false
  separate : e.caller ≠ e.self
  safe : gift = true → e.d.load offset >>> 160 = 0 ∧ e.d.load offset ≠ 0 ∧ e.self ≠ e.d.load offset
  word : e.eth < M
  funded : 0 < e.d.load 4

theorem sendTo {e : Frame} {s : Store} {y n : Nat} (h : Live e s y true n) (k : Nat → Result) :
    destination e n k = k (e.d.load n) := by
  obtain ⟨a,b,c⟩ := h.safe rfl
  simp [destination, reject, branch, flag, need, a,b,c]

theorem paid (e : Frame) (n : Nat) (le : n ≤ e.eth) :
    sub e.eth n = e.eth-n ↔ e.eth-n < M := by
  unfold sub
  rw [show M+e.eth-n=M+(e.eth-n) by omega,Nat.add_mod_left]
  exact Nat.mod_eq_iff_lt (by decide)

theorem purchase (e : Frame) (s m : Store) (x y : Nat) (gift out : Bool)
    (h : Live e s y gift 68) (method : accepts (buyMethod gift out) e.d)
    (credit : e.eth = x + e.d.value) (value : 0 < e.d.value) (live : e.time ≤ e.d.load 36)
    (wy : y < M)
    (t : UniswapV1.Pool)
    (ok : close e s (target e gift 68) y (executeCall e s m) = some t) :
    ∃ dx dy, (if out then UniswapV1.exactOutput else UniswapV1.exactInput)
      (market x y (s 3)) dx dy ∧ t = market (x+dx) (y-dy) (s 3) := by
  have enter : executeCall e s m = if out then buyExact e s (target e gift 68)
      else buy e s (target e gift 68) (e.d.load 4) false := by
    cases gift <;> cases out
    · exact pc0_ethToTokenSwapInput e s m method
    · exact pc0_ethToTokenSwapOutput e s m method
    · exact (pc0_ethToTokenTransferInput e s m method).trans (sendTo h _)
    · exact (pc0_ethToTokenTransferOutput e s m method).trans (sendTo h _)
  have word := h.word
  have base : sub e.eth e.d.value = x := by
    rw [(paid e _ (by omega)).mpr (by omega)]
    omega
  rw [enter] at ok
  cases out
  · simp only [Bool.false_eq_true,↓reduceIte,buy, readReserves h.reserve,base,totalInput _ _ _ _ value] at ok
    by_cases fit : fitsIn e.d.value x y
    · let q := Uni.exactIn e.d.value x y
      have rel : UniswapV1.exactInput (market x y (s 3)) e.d.value q :=
        matchesPrice (out := false) (s 3) fit
      have enough : q ≤ y := rel.2.1
      refine ⟨_,_,rel,?_⟩
      simp [fit,need,pay,externalCall,contractAt,call,V1.purchase,write,reject,branch,flag,
        h.nonstatic,h.reserve.contract,h.reserve.distinct,value.ne',h.funded.ne',Nat.not_lt.mpr live,
        ← show q = Uni.exactIn e.d.value x y from rfl] at ok
      split at ok
      · simpa [close,token,enough,credit] using ok.symm
      · contradiction
    · simp [fit,reject,branch,need,close] at ok
  · simp only [↓reduceIte,buyExact,readReserves h.reserve,base,totalOutput _ _ _ _ h.funded wy] at ok
    by_cases fit : fitsOut (e.d.load 4) x y
    · let q := Uni.exactOut (e.d.load 4) x y
      have rel : UniswapV1.exactOutput (market x y (s 3)) q (e.d.load 4) :=
        matchesPrice (out := true) (s 3) fit
      have enough : e.d.load 4 ≤ y := rel.1.le
      refine ⟨_,_,rel,?_⟩
      simp [fit,need,pay,externalCall,contractAt,call,V1.purchase,write,reject,branch,flag,
        h.nonstatic,h.reserve.contract,h.reserve.distinct,value.ne',h.funded.ne',Nat.not_lt.mpr live,
        ← show q = Uni.exactOut (e.d.load 4) x y from rfl] at ok
      split at ok
      · have le : q ≤ e.d.value := by omega
        have refund : sub e.d.value q = e.d.value-q := by
          unfold sub
          rw [show M+e.d.value-q=M+(e.d.value-q) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        rw [refund] at ok
        split at ok
        · have hx : e.eth = x+q := by omega
          simpa [close,token,enough,hx] using ok.symm
        · have hx : e.eth-(e.d.value-q) = x+q := by omega
          have refundLe : e.d.value-q ≤ e.eth := by omega
          simpa [sendETH,call,need,branch,flag,reject,close,token,enough,hx,refundLe,h.nonstatic,value.ne'] using ok.symm
      · contradiction
    · simp [fit,reject,branch,need,close] at ok

theorem sale (e : Frame) (s m : Store) (y : Nat) (gift out : Bool)
    (h : Live e s y gift 100) (method : accepts (sellMethod gift out) e.d)
    (value : e.d.value = 0) (live : e.time ≤ e.d.load 68) (limit : 0 < e.d.load 36)
    (t : UniswapV1.Pool)
    (ok : close e s (target e gift 100) y (executeCall e s m) = some t) :
    ∃ dx dy, (if out then UniswapV1.exactOutput else UniswapV1.exactInput)
      (market y e.eth (s 3)) dx dy ∧ t = market (e.eth-dy) (y+dx) (s 3) := by
  have enter : executeCall e s m = sell e s (target e gift 100) out := by
    cases gift <;> cases out
    · exact pc0_tokenToEthSwapInput e s m method
    · exact pc0_tokenToEthSwapOutput e s m method
    · exact (pc0_tokenToEthTransferInput e s m method).trans (sendTo h _)
    · exact (pc0_tokenToEthTransferOutput e s m method).trans (sendTo h _)
  rw [enter] at ok
  cases out
  · simp only [Bool.false_eq_true,↓reduceIte,sell,readReserves h.reserve,totalInput _ _ _ _ h.funded] at ok
    by_cases fit : fitsIn (e.d.load 4) y e.eth
    · let q := Uni.exactIn (e.d.load 4) y e.eth
      have rel : UniswapV1.exactInput (market y e.eth (s 3)) (e.d.load 4) q :=
        matchesPrice (out := false) (s 3) fit
      have enough : q ≤ e.eth := rel.2.1
      refine ⟨_,_,rel,?_⟩
      simp [fit,need,reject,branch,flag,h.funded.ne',limit.ne',value,Nat.not_lt.mpr live,
        ← show q = Uni.exactIn (e.d.load 4) y e.eth from rfl] at ok
      split at ok
      · simpa [close,token,sendETH,call,need,reject,branch,flag,deposit,externalCall,
          contractAt,V1.purchase,write,h.reserve.contract,h.reserve.distinct,h.nonstatic,enough,value] using ok.symm
      · contradiction
    · simp [fit,reject,branch,need,close] at ok
  · simp only [↓reduceIte,sell,readReserves h.reserve,totalOutput _ _ _ _ h.funded h.word] at ok
    by_cases fit : fitsOut (e.d.load 4) y e.eth
    · let q := Uni.exactOut (e.d.load 4) y e.eth
      have rel : UniswapV1.exactOutput (market y e.eth (s 3)) q (e.d.load 4) :=
        matchesPrice (out := true) (s 3) fit
      have enough : e.d.load 4 ≤ e.eth := rel.1.le
      refine ⟨_,_,rel,?_⟩
      simp [fit,need,reject,branch,flag,h.funded.ne',limit.ne',value,Nat.not_lt.mpr live,
        ← show q = Uni.exactOut (e.d.load 4) y e.eth from rfl] at ok
      split at ok
      · simpa [close,token,sendETH,call,need,reject,branch,flag,deposit,externalCall,
          contractAt,V1.purchase,write,h.reserve.contract,h.reserve.distinct,h.nonstatic,enough,value] using ok.symm
      · contradiction
    · simp [fit,reject,branch,need,close] at ok

inductive Step : UniswapV1.Pool → UniswapV1.Pool → Prop
  | buy {e : Frame} {s m : Store} {x y : Nat} {gift out : Bool} {t : UniswapV1.Pool}
      (h : Live e s y gift 68) (method : accepts (buyMethod gift out) e.d)
      (credit : e.eth = x + e.d.value) (value : 0 < e.d.value) (live : e.time ≤ e.d.load 36)
      (wy : y < M) (ok : close e s (target e gift 68) y (executeCall e s m) = some t) :
      Step (market x y (s 3)) t
  | sell {e : Frame} {s m : Store} {y : Nat} {gift out : Bool} {t : UniswapV1.Pool}
      (h : Live e s y gift 100) (method : accepts (sellMethod gift out) e.d)
      (value : e.d.value = 0) (live : e.time ≤ e.d.load 68) (limit : 0 < e.d.load 36)
      (ok : close e s (target e gift 100) y (executeCall e s m) = some t) :
      Step (market e.eth y (s 3)) t

theorem preserves {p t : UniswapV1.Pool} (h : Step p t) :
    p shares = t shares ∧ p input * p output ≤ t input * t output := by
  cases h with
  | @buy e s m x y g o t h method credit v live wy ok =>
    obtain ⟨dx,dy,rel,rfl⟩ := purchase e s m x y g o h method credit v live wy t ok
    have pr : UniswapV1.product (market x y (s 3)) dx dy := by
      cases o
      · exact rel.2
      · exact rel.2.2
    exact ⟨rfl,pr.2⟩
  | @sell e s m y g o t h method v live limit ok =>
    obtain ⟨dx,dy,rel,rfl⟩ := sale e s m y g o h method v live limit t ok
    have pr : UniswapV1.product (market y e.eth (s 3)) dx dy := by
      cases o
      · exact rel.2
      · exact rel.2.2
    refine ⟨rfl,?_⟩
    rw [Nat.mul_comm, Nat.mul_comm (market (e.eth-dy) (y+dx) (s 3) input)]
    exact pr.2

theorem history {p t : UniswapV1.Pool} (steps : Relation.ReflTransGen Step p t) :
    p shares = t shares ∧ p input * p output ≤ t input * t output := by
  induction steps with
  | refl => exact ⟨rfl,Nat.le_refl _⟩
  | tail _ step ih => exact ⟨ih.1.trans (preserves step).1, ih.2.trans (preserves step).2⟩

#print axioms purchase
#print axioms sale
#print axioms history
end AMM.V1.Direct
