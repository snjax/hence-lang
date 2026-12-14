import ir.Effects
namespace IR.V1
open AMM AMM.V1
open Dispatch (flag M)
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

-- Classify the first observable effect. A later reply can still abort the action.
theorem passes (v : Nat) (k : Result) :
    reject v k ≠ .revert ↔ v = 0 ∧ k ≠ .revert := by
  simp [reject,branch]

theorem must (v : Nat) (k : Result) :
    need v k ≠ .revert ↔ v ≠ 0 ∧ k ≠ .revert := by
  simp [need,passes,flag]

theorem both (a b : Prop) [Decidable a] [Decidable b] :
    flag a ||| flag b = 0 ↔ ¬ a ∧ ¬ b := by simp [flag]

theorem productOK (x y : Nat) (k : K) :
    checkedMul x y k ≠ .revert ↔ x*y < M ∧ k (x*y) ≠ .revert := by
  rw [multiply]
  by_cases h : x*y < M <;> simp [compute,Op.calc,h]

theorem sumOK (x y : Nat) (k : K) (hx : x < M) (hy : y < M) :
    checkedAdd x y k ≠ .revert ↔ x+y < M ∧ k (x+y) ≠ .revert := by
  rw [increase x y k hx hy]
  by_cases h : x+y < M <;> simp [compute,Op.calc,h]

variable (e : Frame) (s m : Store)

def canBurn (y : Nat) :=
  let n := e.d.load 4
  e.d.value = 0 ∧ 0 < n ∧ e.time < e.d.load 100 ∧
  0 < e.d.load 36 ∧ 0 < e.d.load 68 ∧ 0 < s 3 ∧
  n*e.eth < M ∧ n*y < M ∧
  (e.d.load 36 ≤ n*e.eth/s 3 ∧ e.d.load 68 ≤ n*y/s 3) ∧
  n ≤ s (balanceSlot e e.caller) ∧ n ≤ s 3

theorem burnAdmission (y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.removeLiquidity e.d) :
    invoke e s m ≠ .revert ↔ canBurn e s y := by
  rw [callBound,pc0_removeLiquidity e s m h]
  simp only [burn,readReserves env.toReservesAt,must,productOK,passes,both,write,env.live,Bool.false_eq_true,↓reduceIte]
  simp [flag,canBurn,sendETH,call,env.live,Nat.pos_iff_ne_zero]

def canFirst :=
  e.time < e.d.load 68 ∧ e.d.load 36 ≠ 0 ∧ e.d.value ≠ 0 ∧
  s 7 ≠ 0 ∧ s 6 ≠ 0 ∧ 10^9 ≤ e.d.value ∧ e.codeSize (s 7) ≠ 0 ∧
  e.self ≠ s 7 ∧ e.query (s 7) 0x06f2bf62 (s 6) s = (true,e.self)

theorem firstAdmission (y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.addLiquidity e.d) (empty : s 3 = 0) :
    invoke e s m ≠ .revert ↔ canFirst e s := by
  rw [callBound,pc0_addLiquidity e s m h]
  cases q : e.query (s 7) 0x06f2bf62 (s 6) s with
  | mk ok z =>
    cases ok <;> simp [mint,canFirst,empty,branch,flag,readonly,contractAt,must,passes,
      q,deposit,externalCall,env.contract,env.distinct,write,env.live,call]

def canMint (x y : Nat) :=
  let v := e.d.value
  let n := v*s 3/x
  let t := v*y/x+1
  e.time < e.d.load 68 ∧ e.d.load 36 ≠ 0 ∧ v ≠ 0 ∧ e.d.load 4 ≠ 0 ∧ x ≠ 0 ∧
  v*y < M ∧ t < M ∧ v*s 3 < M ∧ (t ≤ e.d.load 36 ∧ e.d.load 4 ≤ n) ∧
  s (balanceSlot e e.caller)+n < M ∧ s 3+n < M

theorem mintAdmission (x y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.addLiquidity e.d) (filled : s 3 ≠ 0)
    (value : e.eth = x+e.d.value) (word : e.eth < M)
    (bal : s (balanceSlot e e.caller) < M) (total : s 3 < M) :
    invoke e s m ≠ .revert ↔ canMint e s x y := by
  have before : sub e.eth e.d.value = x := by rw [subtract _ _ word (by omega),value,Nat.add_sub_cancel]
  rw [callBound,pc0_addLiquidity e s m h]
  have choose (a b : Result) : branch (flag (s 3 = 0)) a b = b := by simp [branch,flag,filled]
  simp only [mint,choose,before,readReserves env.toReservesAt,must,productOK,
    write,env.live,Bool.false_eq_true,↓reduceIte,canMint]
  refine and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun fit => ?_)
  · simp [flag]
  rw [sumOK _ _ _ ((Nat.div_le_self _ _).trans_lt fit) (by decide),productOK]
  refine and_congr_right fun _ => and_congr_right fun mul => ?_
  have shares := (Nat.div_le_self _ x).trans_lt mul
  simp only [passes,both,sumOK _ _ _ bal shares,sumOK _ _ _ total shares]
  simp [deposit,externalCall,contractAt,env.contract,env.distinct,env.live,call,
    flag,must,passes]


def allowed (x y : Nat) := if s 3 = 0 then canFirst e s else canMint e s x y

def issued (x y tokens n : Nat) (t : Final) :=
  Protocol.Equations (UniswapV1.mint e.d.value tokens n) (market x y (s 3)) t.state ∧
  t.ret = [n] ∧
  if s 3 = 0 then
    tokens = e.d.load 36 ∧ n = e.eth ∧ t.store (balanceSlot e e.caller) = n
  else
    UniswapV1.provide (market x y (s 3)) e.d.value tokens n ∧
    t.store (balanceSlot e e.caller) = s (balanceSlot e e.caller) + n

theorem deposits (x y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.addLiquidity e.d)
    (value : e.eth = x+e.d.value) (word : e.eth < M) (limit : e.d.load 36 < M)
    (bal : s (balanceSlot e e.caller) < M) (total : s 3 < M) :
    (allowed e s x y ∧ ∃ t tokens n, close e s m y = some t ∧ issued e s x y tokens n t) ∨
    (¬ allowed e s x y ∧ invoke e s m = .revert) := by
  by_cases go : invoke e s m = .revert
  · right
    refine ⟨?_,go⟩
    unfold allowed
    split
    next empty => exact fun ok => (firstAdmission e s m y env h empty).mpr ok go
    next filled => exact fun ok => (mintAdmission e s m x y env h filled value word bal total).mpr ok go
  left
  by_cases empty : s 3 = 0
  · have a := (firstAdmission e s m y env h empty).mp go
    refine ⟨by simpa only [allowed,ite_eq_left empty] using a,?_⟩
    obtain ⟨time,maxT,_,fac,tok,amount,code,diff,lookup⟩ := a
    obtain ⟨t,eq,state,ret,balance⟩ := closedFirst e s m x y env h time empty fac tok amount
      maxT code diff lookup value
    refine ⟨t,e.d.load 36,e.eth,eq,?_⟩
    unfold issued
    rw [ite_eq_left empty,empty]
    exact ⟨state,ret,rfl,rfl,balance⟩
  · have a := (mintAdmission e s m x y env h empty value word bal total).mp go
    refine ⟨by simpa only [allowed,ite_eq_right empty] using a,?_⟩
    obtain ⟨time,_,v,minLP,hx,mul,_,prod,⟨maxOK,minOK⟩,d,f⟩ := a
    obtain ⟨t,tokens,n,eq,quote,state,ret,balance⟩ := closedMint e s m x y env h time value
      word (Nat.pos_of_ne_zero hx) v empty (Nat.pos_of_ne_zero minLP) minOK maxOK mul prod limit d f
    refine ⟨t,tokens,n,eq,state,ret,?_⟩
    rw [ite_eq_right empty]
    exact ⟨quote,balance⟩

theorem withdrawals (y : Nat) (env : Environment e s y)
    (h : accepts ABI.V1.removeLiquidity e.d)
    (bal : s (balanceSlot e e.caller) < M) (total : s 3 < M) :
    (canBurn e s y ∧ ∃ t v tokens, close e s m y = some t ∧
      UniswapV1.redeem (market e.eth y (s 3)) (e.d.load 4) v tokens ∧
      Protocol.Equations (UniswapV1.burn v tokens (e.d.load 4)) (market e.eth y (s 3)) t.state ∧
      t.ret = [v,tokens] ∧ t.store (balanceSlot e e.caller)+e.d.load 4 = s (balanceSlot e e.caller)) ∨
    (¬ canBurn e s y ∧ invoke e s m = .revert) := by
  by_cases go : invoke e s m = .revert
  · exact Or.inr ⟨fun ok => (burnAdmission e s m y env h).mpr ok go,go⟩
  have a := (burnAdmission e s m y env h).mp go
  refine Or.inl ⟨a,?_⟩
  obtain ⟨nv,n,time,minE,minT,_,mul,prod,⟨ethOK,tokOK⟩,available,enough⟩ := a
  exact closedBurn e s m y env h time nv n available enough minE.ne' minT.ne' ethOK tokOK
    mul prod bal total

end IR.V1
