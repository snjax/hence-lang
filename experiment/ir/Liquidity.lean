import ir.Rules

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

theorem mulOK {x y : Nat} (ok : x*y < M) (k : K) : checkedMul x y k = k (x*y) := by
  rw [multiply]
  simp [compute,Op.calc,ok]

theorem addOK {x y : Nat} (ok : x+y < M) (k : K) : checkedAdd x y k = k (x+y) := by
  rw [increase _ _ _ (by omega) (by omega)]
  simp [compute,Op.calc,ok]

theorem mintState (x y supply v tokens n : Nat) :
    Protocol.Equations (UniswapV1.mint v tokens n) (market x y supply)
      (market (x+v) (y+tokens) (supply+n)) := by
  intro k
  cases k <;> simp [UniswapV1.mint,Protocol.equation,Protocol.Equation.holds,market]

theorem burnState (x y supply n : Nat) (hs : 0 < supply) (hn : n ≤ supply) :
    let v := n*x/supply
    let tokens := n*y/supply
    Protocol.Equations (UniswapV1.burn v tokens n) (market x y supply)
      (market (x-v) (y-tokens) (supply-n)) := by
  have bounded (a : Nat) : n*a/supply ≤ a := by
    have h := Nat.div_le_div_right (Nat.mul_le_mul_right a hn) (c := supply)
    rwa [Nat.mul_div_cancel_left _ hs] at h
  have xok := bounded x
  have yok := bounded y
  dsimp only
  intro k
  cases k <;> simp [UniswapV1.burn,Protocol.equation,Protocol.Equation.holds,market] <;> omega

variable (e : Frame) (s m : Store)

def collect (t : Store) (tokens shares : Nat) :=
  deposit e t (s 6) tokens fun u => .ok u [shares]
    [⟨[addTopic,e.caller,e.d.value,tokens],[]⟩,⟨[code.transferTopic,0,e.caller],[shares]⟩]

def distribute (t : Store) (eth tokens : Nat) :=
  sendETH e t e.caller eth fun u => pay e u (s 6) e.caller tokens fun w =>
    .ok w [eth,tokens]
      [⟨[removeTopic,e.caller,eth,tokens],[]⟩,⟨[code.transferTopic,e.caller,0],[e.d.load 4]⟩]

-- The first deposit has its own rule. ETH may have been sent before initialization.
theorem first (h : accepts ABI.V1.addLiquidity e.d) (live : e.static = false)
    (time : e.time < e.d.load 68) (empty : s 3 = 0) (factory : s 7 ≠ 0)
    (token : s 6 ≠ 0) (amount : 10^9 ≤ e.d.value) (maxT : e.d.load 36 ≠ 0)
    (existsCode : e.codeSize (s 7) ≠ 0) (distinct : e.self ≠ s 7)
    (lookup : e.query (s 7) 0x06f2bf62 (s 6) s = (true,e.self))
    (x y : Nat) (value : e.eth = x+e.d.value) :
    invoke e s m = collect e s (put (put s 3 e.eth) (balanceSlot e e.caller) e.eth)
      (e.d.load 36) e.eth ∧
    Protocol.Equations (UniswapV1.mint e.d.value (e.d.load 36) e.eth)
      (market x y 0) (market e.eth (y+e.d.load 36) e.eth) := by
  constructor
  · rw [callBound,pc0_addLiquidity e s m h]
    have nz : e.d.value ≠ 0 := by omega
    have lo : ¬ e.d.value < 1000000000 := by omega
    simp [mint,collect,need,flag,branch,reject,write,live,time,empty,factory,token,lo,nz,
      maxT,readonly,contractAt,existsCode,distinct,lookup]
  · simpa only [value,Nat.zero_add] using mintState x y 0 e.d.value (e.d.load 36) e.eth

theorem mintCall (x y : Nat) (h : accepts ABI.V1.addLiquidity e.d) (live : e.static = false)
    (time : e.time < e.d.load 68) (value : e.eth = x+e.d.value) (word : e.eth < M)
    (reserve : ReservesAt e s y) (hx : 0 < x) (v : e.d.value ≠ 0) (hs : s 3 ≠ 0)
    (minLP : 0 < e.d.load 4) (minOK : e.d.load 4 ≤ e.d.value*s 3/x)
    (maxOK : e.d.value*y/x+1 ≤ e.d.load 36)
    (a : e.d.value*y < M) (b : e.d.value*s 3 < M) (c : e.d.load 36 < M)
    (d : s (balanceSlot e e.caller)+e.d.value*s 3/x < M)
    (f : s 3+e.d.value*s 3/x < M) :
    let t := e.d.value*y/x+1
    let n := e.d.value*s 3/x
    let i := balanceSlot e e.caller
    invoke e s m = collect e s (put (put s i (s i+n)) 3 (s 3+n)) t n ∧
    UniswapV1.provide (market x y (s 3)) e.d.value t n ∧
    Protocol.Equations (UniswapV1.mint e.d.value t n) (market x y (s 3))
      (market e.eth (y+t) (s 3+n)) := by
  refine ⟨?_,provide (market x y (s 3)) e.d.value hx,?_⟩
  · have before : sub e.eth e.d.value = x := by rw [subtract _ _ word (by omega),value,Nat.add_sub_cancel]
    have maxT : e.d.load 36 ≠ 0 := ((Nat.succ_pos _).trans_le maxOK).ne'
    rw [callBound,pc0_addLiquidity e s m h]
    simp only [mint,before,readReserves reserve,mulOK a,addOK (maxOK.trans_lt c),mulOK b,
      addOK d,addOK f]
    simp [collect,need,flag,reject,branch,write,time,maxT,v,hs,hx.ne',minLP.ne',live,
      Nat.not_lt.mpr minOK,Nat.not_lt.mpr maxOK]
  · rw [value]
    exact mintState _ _ _ _ _ _

theorem burnCall (y : Nat) (h : accepts ABI.V1.removeLiquidity e.d) (live : e.static = false)
    (time : e.time < e.d.load 100) (nv : e.d.value = 0) (reserve : ReservesAt e s y)
    (n : 0 < e.d.load 4) (available : e.d.load 4 ≤ s (balanceSlot e e.caller))
    (enough : e.d.load 4 ≤ s 3) (minE : e.d.load 36 ≠ 0) (minT : e.d.load 68 ≠ 0)
    (ethOK : e.d.load 36 ≤ e.d.load 4*e.eth/s 3)
    (tokOK : e.d.load 68 ≤ e.d.load 4*y/s 3)
    (a : e.d.load 4*e.eth < M) (b : e.d.load 4*y < M)
    (c : s (balanceSlot e e.caller) < M) (d : s 3 < M) :
    let v := e.d.load 4*e.eth/s 3
    let t := e.d.load 4*y/s 3
    let i := balanceSlot e e.caller
    invoke e s m = distribute e s (put (put s i (s i-e.d.load 4)) 3 (s 3-e.d.load 4)) v t ∧
    UniswapV1.redeem (market e.eth y (s 3)) (e.d.load 4) v t ∧
    Protocol.Equations (UniswapV1.burn v t (e.d.load 4)) (market e.eth y (s 3))
      (market (e.eth-v) (y-t) (s 3-e.d.load 4)) := by
  have hs := n.trans_le enough
  refine ⟨?_,redeem (market e.eth y (s 3)) _ hs enough,burnState _ _ _ _ hs enough⟩
  rw [callBound,pc0_removeLiquidity e s m h]
  simp only [burn,readReserves reserve,mulOK a,mulOK b,subtract _ _ c available,subtract _ _ d enough]
  simp [distribute,need,flag,reject,branch,write,time,nv,n.ne',minE,minT,hs.ne',live,
    Nat.not_lt.mpr ethOK,Nat.not_lt.mpr tokOK,Nat.not_lt.mpr available,Nat.not_lt.mpr enough]
end IR.V1
