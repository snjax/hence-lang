import ir.Rules

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
open ABI.V1
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

variable (e : Frame) (s m : Store)

def routeMethod (factory gift out : Bool) : ABI.Entry :=
  match factory, gift, out with
  | false,false,false => tokenToExchangeSwapInput
  | false,false,true  => tokenToExchangeSwapOutput
  | false,true,false  => tokenToExchangeTransferInput
  | false,true,true   => tokenToExchangeTransferOutput
  | true,false,false  => tokenToTokenSwapInput
  | true,false,true   => tokenToTokenSwapOutput
  | true,true,false   => tokenToTokenTransferInput
  | true,true,true    => tokenToTokenTransferOutput

theorem routedAt (factory gift out : Bool) (h : accepts (routeMethod factory gift out) e.d) :
    invoke e s m = routed e s factory gift out := by
  rw [callBound]
  cases factory <;> cases gift <;> cases out
  · exact pc0_tokenToExchangeSwapInput e s m h
  · exact pc0_tokenToExchangeSwapOutput e s m h
  · exact pc0_tokenToExchangeTransferInput e s m h
  · exact pc0_tokenToExchangeTransferOutput e s m h
  · exact pc0_tokenToTokenSwapInput e s m h
  · exact pc0_tokenToTokenSwapOutput e s m h
  · exact pc0_tokenToTokenTransferInput e s m h
  · exact pc0_tokenToTokenTransferOutput e s m h

-- Passing a pool address and asking the factory for it use different ABI slots.
def addressArg (gift : Bool) := e.d.load (if gift then 164 else 132)

structure Resolved (factory gift : Bool) (pool : Nat) : Prop where
  nonpayable : e.d.value = 0
  addr : addressArg e gift >>> 160 = 0
  dst : gift → e.d.load 132 >>> 160 = 0
  other : gift → factory = false → e.d.load 132 ≠ e.self
  direct : factory = false → addressArg e gift = pool
  lookup : factory → e.codeSize (s 7) ≠ 0 ∧ e.self ≠ s 7 ∧
    e.query (s 7) 0x06f2bf62 (addressArg e gift) s = (true,pool)

theorem resolvedAt (factory gift out : Bool) (pool : Nat)
    (h : accepts (routeMethod factory gift out) e.d) (env : Resolved e s factory gift pool) :
    invoke e s m = route e s (Direct.target e gift 132) pool out := by
  rw [routedAt e s m factory gift out h]
  have clean := env.addr
  have dst := env.dst
  have other := env.other
  cases factory
  · have addr := env.direct rfl
    rw [addr] at clean
    cases gift <;> simp [addressArg] at addr <;>
      simp [routed,Direct.target,reject,branch,flag,addr,clean,dst,other]
  · obtain ⟨c,d,q⟩ := env.lookup rfl
    cases gift <;> simp [addressArg] at q clean <;>
      simp [routed,Direct.target,reject,branch,flag,clean,dst,readonly,contractAt,
        need,env.nonpayable,c,d,q]

-- The second exchange receives a call only after a successful transferFrom.
-- Exact output buys n for a prequoted ETH amount. Exact input forwards a floor.
def forward (pool dst : Nat) (out : Bool) (tokens eth : Nat) : Result :=
  deposit e s (s 6) tokens fun t =>
    externalCall e t pool eth (if out then 0x0b573638 else 0xad65d76d)
      [e.d.load (if out then 4 else 36),e.d.load 100,dst] fun u bought =>
        AMM.V1.purchase e u code.sellTopic tokens eth [if out then tokens else bought]

def continueRoute (pool dst : Nat) (out : Bool) (amount q : Nat) : Result :=
  let tokens := if out then q else amount
  let eth := if out then amount else q
  if out then
    if tokens ≤ e.d.load 36 ∧ eth ≤ e.d.load 68 then forward e s pool dst out tokens eth else .revert
  else
    if e.d.load 68 ≤ eth then forward e s pool dst out tokens eth else .revert

structure Active (pool y : Nat) : Prop extends ReservesAt e s y where
  word : e.eth < M
  poolNonzero : pool ≠ 0
  notSelf : pool ≠ e.self
  timely : e.time ≤ e.d.load 100
  positive : e.d.load 4 ≠ 0
  bound : e.d.load 68 ≠ 0

theorem routedInput (factory gift : Bool) (pool y : Nat)
    (h : accepts (routeMethod factory gift false) e.d)
    (env : Resolved e s factory gift pool) (a : Active e s pool y)
    (minOut : e.d.load 36 ≠ 0) :
    PriceRule false (e.d.load 4) y e.eth (s 3)
      (continueRoute e s pool (Direct.target e gift 132) false (e.d.load 4)) (invoke e s m) := by
  rw [resolvedAt e s m factory gift false pool h env]
  have rule := priceRule false (e.d.load 4) y e.eth (s 3)
    (continueRoute e s pool (Direct.target e gift 132) false (e.d.load 4))
  refine Eq.mpr (congrArg (PriceRule false (e.d.load 4) y e.eth (s 3) _) ?_) rule
  simp only [route,readReserves a.toReservesAt,input]
  simp [need,reject,branch,flag,env.nonpayable,
    a.positive,a.bound,a.poolNonzero,a.notSelf,Nat.not_lt.mpr a.timely,minOut,
    show ∀ x y : Nat, (if x < y then 1 else 0) = 0 ↔ y ≤ x by intros; split <;> simp <;> omega]
  rfl

theorem routedOutput (factory gift : Bool) (pool y eth : Nat)
    (h : accepts (routeMethod factory gift true) e.d)
    (env : Resolved e s factory gift pool) (a : Active e s pool y)
    (c : e.codeSize pool ≠ 0) (q : e.query pool 0x59e94862 (e.d.load 4) s = (true,eth)) :
    PriceRule true eth y e.eth (s 3)
      (continueRoute e s pool (Direct.target e gift 132) true eth) (invoke e s m) := by
  rw [resolvedAt e s m factory gift true pool h env]
  have rule := priceRule true eth y e.eth (s 3)
    (continueRoute e s pool (Direct.target e gift 132) true eth)
  refine Eq.mpr (congrArg (PriceRule true eth y e.eth (s 3) _) ?_) rule
  simp only [route,readReserves a.toReservesAt,output _ _ _ _ a.word]
  simp [need,reject,branch,flag,env.nonpayable,readonly,contractAt,
    a.positive,a.bound,a.poolNonzero,a.notSelf,a.notSelf.symm,Nat.not_lt.mpr a.timely,c,q]
  congr 1
end IR.V1
