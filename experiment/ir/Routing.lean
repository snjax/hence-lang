import ir.Swaps
import ir.Trades
import ir.Admission

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

variable (e : Frame) (s m : Store)

def answer (target sig arg : Nat) := (e.query target sig arg s).2

theorem queried (target sig arg : Nat) (k : K) :
    readonly e s target sig arg k ≠ .revert ↔
      e.codeSize target ≠ 0 ∧ e.self ≠ target ∧
      e.query target sig arg s = (true,answer e s target sig arg) ∧
      k (answer e s target sig arg) ≠ .revert := by
  cases q : e.query target sig arg s with
  | mk ok v => cases ok <;> simp [readonly,contractAt,must,passes,flag,answer,q]

theorem readOK (k : K) :
    reserves e s k ≠ .revert ↔ ReservesAt e s (reserve e s) ∧ k (reserve e s) ≠ .revert := by
  rw [readBalance]
  by_cases ok : liquid e s = true
  · have p := ok
    simp [liquid] at p
    have res : ReservesAt e s (reserve e s) := ⟨p.1,p.2.1,by rw [← p.2.2]; rfl⟩
    simp [res,ok]
  · have bad : ¬ ReservesAt e s (reserve e s) := by
      intro res
      exact ok (by simp [liquid,res.contract,res.distinct,res.tokens])
    simp [ok,bad]

def poolAt (factory gift : Bool) :=
  if factory then answer e s (s 7) 0x06f2bf62 (addressArg e gift) else addressArg e gift

def amountAt (pool : Nat) (out : Bool) :=
  if out then answer e s pool 0x59e94862 (e.d.load 4) else e.d.load 4

def ready (factory gift out : Bool) :=
  let pool := poolAt e s factory gift
  Resolved e s factory gift pool ∧ Active e s pool (reserve e s) ∧
    if out then e.codeSize pool ≠ 0 ∧
      e.query pool 0x59e94862 (e.d.load 4) s = (true,amountAt e s pool out)
    else e.d.load 36 ≠ 0

theorem beforePrice (pool dst : Nat) (out : Bool) (word : e.eth < M)
    (go : route e s dst pool out ≠ .revert) :
    e.d.value = 0 ∧ Active e s pool (reserve e s) ∧
    if out then e.codeSize pool ≠ 0 ∧
      e.query pool 0x59e94862 (e.d.load 4) s = (true,amountAt e s pool out)
    else e.d.load 36 ≠ 0 := by
  cases out
  · simp only [route,Bool.false_eq_true,↓reduceIte,passes,must,readOK] at go
    obtain ⟨nv,time,n,b,p,d,limit,res,_⟩ := go
    simp [flag] at d time
    exact ⟨nv,⟨res,word,p,d,time,n,b⟩,limit⟩
  · simp only [route,↓reduceIte,passes,must,queried,readOK] at go
    obtain ⟨nv,time,n,b,p,d,c,_,q,res,_⟩ := go
    simp [flag] at d time
    exact ⟨nv,⟨res,word,p,d,time,n,b⟩,c,q⟩

theorem admitted (factory gift out : Bool) (word : e.eth < M)
    (go : routed e s factory gift out ≠ .revert) : ready e s factory gift out := by
  cases factory <;> cases gift <;>
    simp only [routed,Bool.false_eq_true,↓reduceIte,passes,queried] at go
  · obtain ⟨addr,r⟩ := go
    obtain ⟨nv,a,other⟩ := beforePrice e s _ _ _ word r
    exact ⟨⟨nv,addr,by simp,by simp,fun _ => rfl,by simp⟩,a,other⟩
  · obtain ⟨dst,d,addr,r⟩ := go
    obtain ⟨nv,a,other⟩ := beforePrice e s _ _ _ word r
    simp [flag] at d
    exact ⟨⟨nv,addr,fun _ => dst,fun _ _ => d,fun _ => rfl,by simp⟩,a,other⟩
  · obtain ⟨addr,nv,c,d,q,r⟩ := go
    obtain ⟨_,a,other⟩ := beforePrice e s _ _ _ word r
    exact ⟨⟨nv,addr,by simp,by simp,by simp,fun _ => ⟨c,d,q⟩⟩,a,other⟩
  · obtain ⟨dst,addr,nv,c,d,q,r⟩ := go
    obtain ⟨_,a,other⟩ := beforePrice e s _ _ _ word r
    exact ⟨⟨nv,addr,fun _ => dst,by simp,by simp,fun _ => ⟨c,d,q⟩⟩,a,other⟩

-- Covers all eight selectors, including failures of the factory and price reads.
theorem allRoutes (factory gift out : Bool) (word : e.eth < M)
    (h : accepts (routeMethod factory gift out) e.d) :
    let pool := poolAt e s factory gift
    let amount := amountAt e s pool out
    (ready e s factory gift out ∧ PriceRule out amount (reserve e s) e.eth (s 3)
        (continueRoute e s pool (Direct.target e gift 132) out amount) (invoke e s m)) ∨
    (¬ ready e s factory gift out ∧ invoke e s m = .revert) := by
  by_cases r : ready e s factory gift out
  · refine Or.inl ⟨r,?_⟩
    obtain ⟨env,a,lim⟩ := r
    cases out
    · exact routedInput e s m factory gift _ _ h env a lim
    · exact routedOutput e s m factory gift _ _ _ h env a lim.1 lim.2
  · refine Or.inr ⟨r,?_⟩
    rw [routedAt e s m factory gift out h]
    exact Classical.byContradiction (fun go => r (admitted e s _ _ _ word go))
end IR.V1
