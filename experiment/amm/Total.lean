import amm.EndToEnd
namespace AMM.V1
open Dispatch (M flag)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem bad (x y : Nat) (_hx : 0 < x) (h : M ≤ x*y) : badMul x y = 1 := by
  have ne : mul x y / x ≠ y := by
    intro eq
    have le := Nat.div_mul_le_self (mul x y) x
    rw [eq,Nat.mul_comm y x] at le
    exact (Nat.not_le.mpr (Nat.mod_lt (x*y) (by decide : 0 < M))) (h.trans le)
  simp [badMul,flag,ne]

private theorem wraps (x y : Nat) (hx : x < M) (hy : y < M) (h : M ≤ x+y) :
    add x y < x := by
  unfold add
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  omega

def fitsIn (a x y : Nat) := decide (0 < x ∧ 0 < y ∧ x*1000+a*997 < M ∧ a*997*y < M)
def fitsOut (a x y : Nat) := decide (0 < x ∧ a < y ∧ (y-a)*997 < M ∧
  x*a*1000 < M ∧ x*a*1000/((y-a)*997)+1 < M)

theorem totalInput (a x y : Nat) (ret : Nat → Result) (ha : 0 < a) :
    priceIn a x y ret = if fitsIn a x y then ret (Uni.exactIn a x y) else .revert := by
  simp only [fitsIn,decide_eq_true_eq]
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · by_cases sum : x*1000+a*997 < M
      · by_cases prod : a*997*y < M
        · rw [ite_eq_left ⟨hx,hy,sum,prod⟩]
          exact lowerInput _ _ _ _ ha hx hy sum prod
        · have pos : 0 < a*997 := by omega
          have fit : a*997 < M := by omega
          have eq : mul a 997 = a*997 := Nat.mod_eq_of_lt fit
          simp [priceIn,prod,eq,nonzero,bad _ _ pos (Nat.le_of_not_lt prod),reject,branch,flag,pos.ne']
      · by_cases fa : a*997 < M
        · by_cases fx : x*1000 < M
          · have under := wraps _ _ fx fa (Nat.le_of_not_lt sum)
            have f : mul a 997 = a*997 := Nat.mod_eq_of_lt fa
            have g : mul x 1000 = x*1000 := Nat.mod_eq_of_lt fx
            simp [priceIn,sum,f,g,under,reject,branch,flag]
          · simp [priceIn,sum,bad _ _ hx (Nat.le_of_not_lt fx),reject,branch,flag]
        · simp [priceIn,sum,bad _ _ ha (Nat.le_of_not_lt fa),nonzero,ha.ne',reject,branch,flag]
    · simp [priceIn,show y = 0 by omega,reject,branch,flag]
  · simp [priceIn,show x = 0 by omega,reject,branch,flag]

theorem totalOutput (a x y : Nat) (ret : Nat → Result) (ha : 0 < a) (word : y < M) :
    priceOut a x y ret = if fitsOut a x y then ret (Uni.exactOut a x y) else .revert := by
  simp only [fitsOut,decide_eq_true_eq]
  by_cases hx : 0 < x
  · by_cases hy : a < y
    · have eq : sub y a = y-a := by
        unfold sub
        rw [show M+y-a=M+(y-a) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      by_cases fit : (y-a)*997 < M
      · by_cases prod : x*a*1000 < M
        · have last : x*a*1000/((y-a)*997)+1 < M := by
            by_contra h
            have mul := Nat.div_mul_le_self (x*a*1000) ((y-a)*997)
            have lb : 2 ≤ (y-a)*997 := by omega
            have le := Nat.mul_le_mul_left (x*a*1000/((y-a)*997)) lb
            omega
          rw [ite_eq_left ⟨hx,hy,fit,prod,last⟩]
          exact lowerOutput _ _ _ _ ha hx hy word fit prod last
        · by_cases fx : x*a < M
          · have pos := Nat.mul_pos hx ha
            have f : mul x a = x*a := Nat.mod_eq_of_lt fx
            simp [priceOut,prod,bad _ _ pos (Nat.le_of_not_lt prod),nonzero,f,pos.ne',reject,branch,flag]
          · simp [priceOut,prod,bad _ _ hx (Nat.le_of_not_lt fx),nonzero,hx.ne',reject,branch,flag]
      · have pos : 0 < y-a := by omega
        simp [priceOut,fit,bad _ _ pos (Nat.le_of_not_lt fit),hy.ne',eq,reject,branch,flag]
    · simp [priceOut,hy,reject,branch,flag]
  · simp [priceOut,show x = 0 by omega,reject,branch,flag]
#print axioms totalInput
#print axioms totalOutput

def quoteABI (rev out : Bool) :=
  if rev then (if out then ABI.V1.getTokenToEthOutputPrice else ABI.V1.getTokenToEthInputPrice)
  else if out then ABI.V1.getEthToTokenOutputPrice else ABI.V1.getEthToTokenInputPrice

def ready (e : Frame) (s : Store) : Bool :=
  decide (e.d.value = 0 ∧ 0 < e.d.load 4 ∧ e.codeSize (s 6) ≠ 0 ∧ e.self ≠ s 6 ∧
    (e.balanceOf (s 6) e.self s).1 = true)

def fitsPrice (out : Bool) := if out then fitsOut else fitsIn
def computed (out : Bool) := if out then Uni.exactOut else Uni.exactIn
def relationAt (out : Bool) (a x y shares q : Nat) :=
  if out then UniswapV1.exactOutput (market x y shares) q a
  else UniswapV1.exactInput (market x y shares) a q

theorem matchesPrice {out : Bool} {a x y : Nat} (shares : Nat)
    (ok : fitsPrice out a x y) : relationAt out a x y shares (computed out a x y) := by
  cases out
  · simp only [fitsPrice, Bool.false_eq_true, ↓reduceIte, fitsIn,decide_eq_true_eq] at ok
    exact inputSpec (market x y shares) _ ok.1
  · simp only [fitsPrice, ↓reduceIte, fitsOut,decide_eq_true_eq] at ok
    exact outputSpec (market x y shares) _ ok.2.1

theorem quoteGate (e : Frame) (s : Store) (rev out : Bool) :
    quote e s (if out then priceOut else priceIn) rev =
    if ready e s then
      let b := (e.balanceOf (s 6) e.self s).2
      (if out then priceOut else priceIn) (e.d.load 4)
        (if rev then b else e.eth) (if rev then e.eth else b) (fun q => .ok s [q] [])
    else .revert := by
  unfold quote reserves ready
  cases h : e.balanceOf (s 6) e.self s with
  | mk ok b =>
    cases ok <;> simp [reject,branch,flag]
    split_ifs <;> first | rfl | exfalso; omega

-- No prior success, live reserves, or no-overflow hypotheses. Failure is
-- determined by the interface, the external response and the arithmetic domain.
theorem allQuotes (e : Frame) (s m : Store) (rev out : Bool)
    (h : accepts (quoteABI rev out) e.d)
    (ethWord : e.eth < M) (balanceWord : (e.balanceOf (s 6) e.self s).2 < M) :
    let b := (e.balanceOf (s 6) e.self s).2
    let x := if rev then b else e.eth
    let y := if rev then e.eth else b
    let a := e.d.load 4
    if ready e s && fitsPrice out a x y then
      ∃ q, executeCall e s m = .ok s [q] [] ∧ relationAt out a x y (s 3) q
    else executeCall e s m = .revert := by
  have enter : executeCall e s m = quote e s (if out then priceOut else priceIn) rev := by
    cases rev <;> cases out
    · exact pc0_getEthToTokenInputPrice e s m h
    · exact pc0_getEthToTokenOutputPrice e s m h
    · exact pc0_getTokenToEthInputPrice e s m h
    · exact pc0_getTokenToEthOutputPrice e s m h
  dsimp only
  rw [enter,quoteGate]
  by_cases live : ready e s = true
  · simp only [live, Bool.true_and, ↓reduceIte]
    have ha : 0 < e.d.load 4 := (of_decide_eq_true live).2.1
    have fit : (if rev then e.eth else (e.balanceOf (s 6) e.self s).2) < M := by
      split <;> assumption
    let b := (e.balanceOf (s 6) e.self s).2
    let x := if rev then b else e.eth
    let y := if rev then e.eth else b
    let f := fun q => Result.ok s [q] []
    by_cases good : fitsPrice out (e.d.load 4) x y = true
    · rw [ite_eq_left good]
      refine ⟨_,?_,matchesPrice (s 3) good⟩
      cases out
      · exact (totalInput _ x y f ha).trans (ite_eq_left good)
      · exact (totalOutput _ x y f ha fit).trans (ite_eq_left good)
    · rw [ite_eq_right good]
      cases out
      · exact (totalInput _ x y f ha).trans (ite_eq_right good)
      · exact (totalOutput _ x y f ha fit).trans (ite_eq_right good)
  · simp [live]
#print axioms allQuotes
end AMM.V1
