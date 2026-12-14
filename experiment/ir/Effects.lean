import ir.Liquidity

namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
set_option maxHeartbeats 2500000
set_option maxRecDepth 32000

-- A successful environment pays ETH and transfers exactly the requested tokens.
-- Every continuation resumes with the storage actually visible at CALL.
-- The decoder extracts the new reserves from the requests, not from the DSL.
structure Final where
  state : UniswapV1.Pool
  store : Store
  ret : List Nat
  logs : List Log

def drive (e : Frame) (token : Nat) : Nat → Nat → Nat → Result → Option Final
  | _, x, y, .ok t data logs => some ⟨market x y (t 3),t,data,logs⟩
  | fuel+1, x, y, .call req resume =>
    let next := fun a b => drive e token fuel a b (resume ⟨true,1,req.visible⟩)
    if req.static then none else
    match req.selector,req.args with
    | none,[] =>
      if req.target = e.caller ∧ req.value ≤ x then next (x-req.value) y else none
    | some 0x23b872dd,[src,dst,n] =>
      if req.target = token ∧ req.value = 0 ∧ src = e.caller ∧ dst = e.self
      then next x (y+n) else none
    | some 0xa9059cbb,[dst,n] =>
      if req.target = token ∧ req.value = 0 ∧ dst = e.caller ∧ n ≤ y
      then next x (y-n) else none
    | _,_ => none
  | _,_,_,_ => none

variable (e : Frame) (s m : Store)

structure Environment (y : Nat) : Prop extends ReservesAt e s y where
  live : e.static = false
  externalOwner : e.caller ≠ e.self
  isolated : balanceSlot e e.caller ≠ 3

def close (y : Nat) := drive e (s 6) 2 e.eth y (invoke e s m)

theorem closeDeposit {y : Nat} (env : Environment e s y) (t : Store) (tokens n : Nat)
    (callEq : invoke e s m = collect e s t tokens n) :
    close e s m y = some ⟨market e.eth (y+tokens) (t 3),t,[n],
      [⟨[addTopic,e.caller,e.d.value,tokens],[]⟩,⟨[code.transferTopic,0,e.caller],[n]⟩]⟩ := by
  simp [close,callEq,collect,deposit,externalCall,contractAt,env.contract,env.distinct,
    need,flag,reject,branch,call,env.live,drive]

theorem closeWithdrawal {y : Nat} (env : Environment e s y) (t : Store) (v tokens : Nat)
    (eth : v ≤ e.eth) (tok : tokens ≤ y)
    (callEq : invoke e s m = distribute e s t v tokens) :
    close e s m y = some ⟨market (e.eth-v) (y-tokens) (t 3),t,[v,tokens],
      [⟨[removeTopic,e.caller,v,tokens],[]⟩,⟨[code.transferTopic,e.caller,0],[e.d.load 4]⟩]⟩ := by
  simp [close,callEq,distribute,sendETH,pay,externalCall,contractAt,env.contract,env.distinct,
    need,flag,reject,branch,call,env.live,drive,eth,tok]

theorem closedFirst (x y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.addLiquidity e.d) (time : e.time < e.d.load 68)
    (empty : s 3 = 0) (factory : s 7 ≠ 0) (token : s 6 ≠ 0)
    (amount : 10^9 ≤ e.d.value) (maxT : e.d.load 36 ≠ 0)
    (existsCode : e.codeSize (s 7) ≠ 0) (distinct : e.self ≠ s 7)
    (lookup : e.query (s 7) 0x06f2bf62 (s 6) s = (true,e.self))
    (value : e.eth = x+e.d.value) :
    ∃ t, close e s m y = some t ∧
      Protocol.Equations (UniswapV1.mint e.d.value (e.d.load 36) e.eth)
        (market x y 0) t.state ∧
      t.ret = [e.eth] ∧ t.store (balanceSlot e e.caller) = e.eth := by
  obtain ⟨callEq,changes⟩ := first e s m h env.live time empty factory token amount maxT
    existsCode distinct lookup x y value
  refine ⟨_,closeDeposit e s m env _ _ _ callEq,?_,rfl,?_⟩
  · simpa [put,Ne.symm env.isolated] using changes
  · simp [put]

theorem closedMint (x y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.addLiquidity e.d) (time : e.time < e.d.load 68)
    (value : e.eth = x+e.d.value) (word : e.eth < M) (hx : 0 < x)
    (v : e.d.value ≠ 0) (hs : s 3 ≠ 0) (minLP : 0 < e.d.load 4)
    (minOK : e.d.load 4 ≤ e.d.value*s 3/x) (maxOK : e.d.value*y/x+1 ≤ e.d.load 36)
    (a : e.d.value*y < M) (b : e.d.value*s 3 < M) (c : e.d.load 36 < M)
    (d : s (balanceSlot e e.caller)+e.d.value*s 3/x < M) (f : s 3+e.d.value*s 3/x < M) :
    ∃ t tokens n, close e s m y = some t ∧
      UniswapV1.provide (market x y (s 3)) e.d.value tokens n ∧
      Protocol.Equations (UniswapV1.mint e.d.value tokens n) (market x y (s 3)) t.state ∧
      t.ret = [n] ∧ t.store (balanceSlot e e.caller) = s (balanceSlot e e.caller)+n := by
  obtain ⟨callEq,quote,changes⟩ := mintCall e s m x y h env.live time value word env.toReservesAt
    hx v hs minLP minOK maxOK a b c d f
  refine ⟨_,_,_,closeDeposit e s m env _ _ _ callEq,quote,?_,rfl,?_⟩
  · exact changes
  · simp [put,env.isolated]

theorem closedBurn (y : Nat) (env : Environment e s y) (h : accepts ABI.V1.removeLiquidity e.d)
    (time : e.time < e.d.load 100) (nv : e.d.value = 0) (n : 0 < e.d.load 4)
    (available : e.d.load 4 ≤ s (balanceSlot e e.caller))
    (enough : e.d.load 4 ≤ s 3) (minE : e.d.load 36 ≠ 0) (minT : e.d.load 68 ≠ 0)
    (ethOK : e.d.load 36 ≤ e.d.load 4*e.eth/s 3)
    (tokOK : e.d.load 68 ≤ e.d.load 4*y/s 3)
    (a : e.d.load 4*e.eth < M) (b : e.d.load 4*y < M)
    (c : s (balanceSlot e e.caller) < M) (d : s 3 < M) :
    ∃ t v tokens, close e s m y = some t ∧
      UniswapV1.redeem (market e.eth y (s 3)) (e.d.load 4) v tokens ∧
      Protocol.Equations (UniswapV1.burn v tokens (e.d.load 4)) (market e.eth y (s 3)) t.state ∧
      t.ret = [v,tokens] ∧ t.store (balanceSlot e e.caller)+e.d.load 4 = s (balanceSlot e e.caller) := by
  obtain ⟨callEq,quote,changes⟩ := burnCall e s m y h env.live time nv env.toReservesAt
    n available enough minE minT ethOK tokOK a b c d
  have bounded (r : Nat) : e.d.load 4*r/s 3 ≤ r := by
    have le := Nat.div_le_div_right (Nat.mul_le_mul_right r enough) (c := s 3)
    rwa [Nat.mul_div_cancel_left _ (n.trans_le enough)] at le
  refine ⟨_,_,_,closeWithdrawal e s m env _ _ _ (bounded e.eth) (bounded y) callEq,
    quote,?_,rfl,?_⟩
  · exact changes
  · simp [put,env.isolated,Nat.sub_add_cancel available]
end IR.V1
