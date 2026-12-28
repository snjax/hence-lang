import Hence.Core.Exec.State

/-! Interval analysis under a path condition. It resolves branches the path has
already decided, turns a known selector into a literal and bounds storage keys.
An interval may always be widened, so losing precision is safe. -/
namespace Hence.Core.Exec
open EVM World

abbrev Range := Nat × Nat

def Range.full : Range := (0,modulus-1)
def Range.bit : Range := (0,1)
def Range.meet (a b : Range) : Range := (max a.1 b.1,min a.2 b.2)
def Range.join (a b : Range) : Range := (min a.1 b.1,max a.2 b.2)
def Range.fits (r : Range) : Range := if r.2 < modulus then r else .full

/-- What one fact says about a term directly. -/
def Fact.range (t : W) : Fact → Range
  | .test (.bin .lt x (.lit n)) b | .test (.bin .gt (.lit n) x) b =>
    if x = t then if b then (0,n%modulus-1) else (n%modulus,modulus-1) else .full
  | .test (.bin .lt (.lit n) x) b | .test (.bin .gt x (.lit n)) b =>
    if x = t then if b then (n%modulus+1,modulus-1) else (0,n%modulus) else .full
  | .test (.bin .eq (.lit n) x) true => if x = t then (n%modulus,n%modulus) else .full
  | .test (.bin .shr (.lit n) x) false =>
    if x = t ∧ n < 256 then (0,2^n-1) else .full
  | .test x false => if x = t then (0,0) else .full
  | _ => .full

/-- The mask of the lowest bits in `u`, if `u` is `t` behind a mask. -/
def W.clipped (t : W) : W → Option Nat
  | .bin .and (.lit m) x | .bin .and x (.lit m) => if x = t then some (m%modulus) else none
  | _ => none

/-- A word that a mask leaves as it is does not exceed the mask. Compilers test the type of an argument in this way. -/
def Fact.clip (t : W) : Fact → Range
  | .test (.bin .eq a b) true | .test (.bin .sub a b) false =>
    if a = t then (match W.clipped t b with | some m => (0,m) | none => .full)
    else if b = t then (match W.clipped t a with | some m => (0,m) | none => .full) else .full
  | _ => .full

/-- The interval without one of its ends. -/
def Range.skip (r : Range) (n : Nat) : Range :=
  if r.1 = n then (n+1,r.2) else if r.2 = n then (r.1,n-1) else r

/-- A value that a fact excludes. The path through a loop that counts down to zero excludes one after the other,
and a bound on the first counter ends it. -/
def Fact.without (t : W) (r : Range) : Fact → Range
  | .test (.bin .eq (.lit n) x) false => if x = t then r.skip (n%modulus) else r
  | .test x true => if x = t then r.skip 0 else r
  | _ => r

/-- An interval for `x < y` and one for `x = y`. -/
def Range.less (a b : Range) : Range :=
  if a.2 < b.1 then (1,1) else if b.2 ≤ a.1 then (0,0) else .bit
def Range.same (a b : Range) : Range :=
  if a.2 < b.1 ∨ b.2 < a.1 then (0,0) else if a.1 = a.2 ∧ b = a then (1,1) else .bit

/-- The sign of all numbers of an interval, if it is the same. -/
def Range.sign (r : Range) : Option Bool :=
  if r.2 < 2^255 then some false else if 2^255 ≤ r.1 then some true else none

/-- An interval for the signed `x < y`. -/
def Range.below (a b : Range) : Range :=
  match a.sign, b.sign with
  | some p, some q => if p = q then a.less b else if p then (1,1) else (0,0)
  | _, _ => .bit

def Bin.wide : Bin → Range → Range → Range
  | .add, a, b => -- compilers subtract a constant by adding its complement, and then every sum passes 2^256
    if modulus ≤ a.1+b.1 ∧ a.2+b.2 < 2*modulus then (a.1+b.1-modulus,a.2+b.2-modulus) else Range.fits (a.1+b.1,a.2+b.2)
  | .mul, a, b => Range.fits (a.1*b.1,a.2*b.2)
  | .sub, a, b => if b.2 ≤ a.1 then (a.1-b.2,a.2-b.1) else
    if a.2 < b.1 ∧ b.2 ≤ modulus then (a.1+modulus-b.2,a.2+modulus-b.1) else .full
  | .div, a, _ => (0,a.2)
  | .mod, a, b => (0,min a.2 (b.2-1))
  | .lt, a, b => a.less b
  | .gt, a, b => b.less a
  | .eq, a, b => a.same b
  | .slt, a, b => a.below b
  | .sgt, a, b => b.below a
  | .and, a, b => (0,min a.2 b.2)
  | .or, a, b => (max a.1 b.1,2^(max a.2 b.2).log2.succ-1)
  | .xor, a, b => (0,2^(max a.2 b.2).log2.succ-1)
  | .byte, _, _ => (0,255)
  | .shl, a, b => if a.1 = a.2 ∧ a.1 < 256 then Range.fits (b.1<<<a.1,b.2<<<a.1) else .full
  | .shr, a, b => if a.1 = a.2 then (b.1>>>a.1,b.2>>>a.1) else (0,b.2)

/-- Two known numbers give a known number. -/
def Bin.range (op : Bin) (a b : Range) : Range :=
  if a.1 = a.2 ∧ b.1 = b.2 then (op.eval a.1 b.1,op.eval a.1 b.1) else op.wide a b

def Un.range : Un → Range → Range
  | .iszero, a => if a.2 = 0 then (1,1) else if a.1 ≠ 0 then (0,0) else .bit
  | .not, a => (modulus-1-a.2,modulus-1-a.1)

def named (path : List Fact) (i : Nat) : Option W :=
  path.findSome? fun | .name j w => if j = i then some w else none | _ => none

/-- Calldata and answers are much shorter, see `Val.WF.short`. -/
def Buf.range : Buf → Range
  | .data | .reply _ => (0,2^64-1)
  | _ => .full

/-- `go` bounds the direct parts of the term. -/
def W.shape (path : List Fact) (go : W → Range) : W → Range
  | .lit k => (k%modulus,k%modulus)
  | .caller | .self => (0,2^160-1)
  | .size b => b.range
  | .un op a => op.range (go a)
  | .bin op a b => op.range (go a) (go b)
  | .addmod _ _ m => (0,(go m).2-1)
  | .mulmod a b m => if (go a).2 = 0 ∨ (go b).2 = 0 then (0,0) else (0,(go m).2-1)
  | .ite c a b => let r := go c; if r.2 = 0 then go b else if r.1 ≠ 0 then go a else (go a).join (go b)
  | .var i => match named path i with
    | some w => go w
    | none => .full
  | _ => .full

def W.range (path : List Fact) : Nat → W → Range
  | 0, _ => .full
  | n+1, t => path.foldr (fun f r => f.without t ((r.meet (f.range t)).meet (f.clip t))) (t.shape path (W.range path n))

def Range.Has (r : Range) (n : Nat) : Prop := r.1 ≤ n ∧ n ≤ r.2

theorem Range.full_has {n : Nat} (h : n < modulus) : Range.full.Has n := by
  unfold full Has; dsimp only; omega

theorem Range.bit_has (p : Prop) [Decidable p] : Range.bit.Has (flag p) := by
  unfold bit Has flag; split <;> decide

theorem Range.less_has {a b : Range} {x y : Nat} (hx : a.Has x) (hy : b.Has y) :
    (a.less b).Has (flag (x < y)) := by
  simp only [Has] at hx hy
  unfold less
  split
  · unfold flag; rw [ite_eq_left (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  split
  · unfold flag; rw [ite_eq_right (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact bit_has _

theorem Range.same_has {a b : Range} {x y : Nat} (hx : a.Has x) (hy : b.Has y) :
    (a.same b).Has (flag (x = y)) := by
  simp only [Has] at hx hy
  unfold same
  split
  · unfold flag; rw [ite_eq_right (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  split
  · next h =>
    obtain ⟨h,rfl⟩ := h
    unfold flag; rw [ite_eq_left (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact bit_has _

theorem flag_zero (p : Prop) [Decidable p] : flag p = 0 ↔ ¬p := by
  unfold flag; split <;> simp_all

theorem flag_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : flag p = flag q := by
  unfold flag; by_cases e : p
  · rw [ite_eq_left e,ite_eq_left (h.mp e)]
  · rw [ite_eq_right e,ite_eq_right (mt h.mpr e)]

theorem Range.sign_has {r : Range} {x : Nat} {b : Bool} (h : r.sign = some b) (hx : r.Has x) (small : x < modulus) :
    signedWord x = if b then (x:Int) - modulus else x := by
  simp only [Has] at hx
  unfold sign at h
  unfold signedWord
  split at h
  · cases h; rw [ite_eq_left (by omega)]; rfl
  split at h
  · cases h; rw [ite_eq_right (by omega)]; rfl
  · contradiction

/-- Between two words of the same sign the signed order is the usual one. -/
theorem signed_lt {a b : Range} {x y : Nat} {p : Bool} (ha : a.sign = some p) (hb : b.sign = some p) (hx : a.Has x)
    (hy : b.Has y) (lx : x < modulus) (ly : y < modulus) : signedWord x < signedWord y ↔ x < y := by
  rw [Range.sign_has ha hx lx,Range.sign_has hb hy ly]
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem Range.below_has {a b : Range} {x y : Nat} (hx : a.Has x) (hy : b.Has y) (lx : x < modulus) (ly : y < modulus) :
    (a.below b).Has (flag (signedWord x < signedWord y)) := by
  unfold below
  split
  · next p q ha hb =>
    split
    · next e =>
      subst e
      rw [flag_congr (signed_lt ha hb hx hy lx ly)]
      exact less_has hx hy
    · next ne =>
      rw [sign_has ha hx lx,sign_has hb hy ly]
      cases p <;> cases q <;> try exact absurd rfl ne
      · simp only [Bool.false_eq_true,↓reduceIte]
        unfold flag; rw [ite_eq_right (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      · simp only [Bool.false_eq_true,↓reduceIte]
        unfold flag; rw [ite_eq_left (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact bit_has _

theorem Range.meet_has {a b : Range} {n : Nat} (ha : a.Has n) (hb : b.Has n) : (a.meet b).Has n :=
  ⟨Nat.max_le.mpr ⟨ha.1,hb.1⟩,Nat.le_min.mpr ⟨ha.2,hb.2⟩⟩

private theorem lt_pow_log (x m : Nat) (h : x ≤ m) : x < 2^m.log2.succ :=
  Nat.lt_of_le_of_lt h Nat.lt_log2_self

private theorem Bin.wide_has (op : Bin) {a b : Range} {x y : Nat} (hx : a.Has x) (hy : b.Has y)
    (lx : x < modulus) (ly : y < modulus) : (op.wide a b).Has (op.eval x y) := by
  have w := op.eval_lt lx ly
  obtain ⟨a1,a2⟩ := hx
  obtain ⟨b1,b2⟩ := hy
  cases op <;> simp only [Bin.wide]
  case add =>
    split
    · next h =>
      simp only [eval]
      rw [show x+y = x+y-modulus+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      constructor <;> dsimp only <;> omega
    unfold Range.fits; split
    · next h =>
      dsimp only at h
      simp only [eval]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.add_le_add a1 b1,Nat.add_le_add a2 b2⟩
    · exact Range.full_has w
  case mul =>
    unfold Range.fits; split
    · next h =>
      dsimp only at h
      have up := Nat.mul_le_mul a2 b2
      simp only [eval]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul a1 b1,up⟩
    · exact Range.full_has w
  case sub =>
    split
    · next h =>
      simp only [eval]
      have e : (x+modulus-y)%modulus = x-y := by
        rw [show x+modulus-y = x-y+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      rw [e]
      constructor <;> dsimp only <;> omega
    split
    · simp only [eval]
      rw [Nat.mod_eq_of_lt (by omega)]
      constructor <;> dsimp only <;> omega
    · exact Range.full_has w
  case div => exact ⟨Nat.zero_le _,Nat.le_trans (Nat.div_le_self _ _) a2⟩
  case mod =>
    refine ⟨Nat.zero_le _,?_⟩
    simp only [eval]
    split
    · exact Nat.zero_le _
    · next nz =>
      have := Nat.mod_lt x (Nat.pos_of_ne_zero nz)
      exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) a2,by omega⟩
  case lt => exact Range.less_has ⟨a1,a2⟩ ⟨b1,b2⟩
  case gt => exact Range.less_has ⟨b1,b2⟩ ⟨a1,a2⟩
  case eq => exact Range.same_has ⟨a1,a2⟩ ⟨b1,b2⟩
  case slt => exact Range.below_has ⟨a1,a2⟩ ⟨b1,b2⟩ lx ly
  case sgt => exact Range.below_has ⟨b1,b2⟩ ⟨a1,a2⟩ ly lx
  case and =>
    exact ⟨Nat.zero_le _,Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left a2,Nat.le_trans Nat.and_le_right b2⟩⟩
  case or =>
    refine ⟨Nat.max_le.mpr ⟨Nat.le_trans a1 Nat.left_le_or,Nat.le_trans b1 Nat.right_le_or⟩,?_⟩
    exact Nat.le_sub_one_of_lt (Nat.or_lt_two_pow
      (lt_pow_log _ _ (Nat.le_trans a2 (Nat.le_max_left _ _)))
      (lt_pow_log _ _ (Nat.le_trans b2 (Nat.le_max_right _ _))))
  case xor =>
    refine ⟨Nat.zero_le _,?_⟩
    exact Nat.le_sub_one_of_lt (Nat.xor_lt_two_pow
      (lt_pow_log _ _ (Nat.le_trans a2 (Nat.le_max_left _ _)))
      (lt_pow_log _ _ (Nat.le_trans b2 (Nat.le_max_right _ _))))
  case byte =>
    refine ⟨Nat.zero_le _,?_⟩
    simp only [eval,byteAt]
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · exact Nat.zero_le _
  case shl =>
    split
    · next e =>
      have e' : x = a.1 := by omega
      subst e'
      unfold Range.fits
      split
      · next h =>
        dsimp only at h
        have lo : b.1<<<a.1 ≤ y<<<a.1 := by simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ b1
        have up : y<<<a.1 ≤ b.2<<<a.1 := by simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ b2
        simp only [eval]
        rw [ite_eq_left e.2,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt up h)]
        exact ⟨lo,up⟩
      · exact Range.full_has w
    · exact Range.full_has w
  case shr =>
    split
    · next e =>
      have e : x = a.1 := by omega
      subst e
      simp only [eval]
      constructor <;> dsimp only <;> simp only [Nat.shiftRight_eq_div_pow] <;>
        exact Nat.div_le_div_right (by assumption)
    · exact ⟨Nat.zero_le _,Nat.le_trans (Nat.shiftRight_le _ _) b2⟩

theorem Bin.range_has (op : Bin) {a b : Range} {x y : Nat} (hx : a.Has x) (hy : b.Has y)
    (lx : x < modulus) (ly : y < modulus) : (op.range a b).Has (op.eval x y) := by
  unfold range
  split
  · next e =>
    have hx := hx; have hy := hy
    simp only [Range.Has] at hx hy
    rw [show x = a.1 by omega,show y = b.1 by omega]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · exact wide_has op hx hy lx ly

theorem Un.range_has (op : Un) {a : Range} {x : Nat} (hx : a.Has x) : (op.range a).Has (op.eval x) := by
  have hx := hx
  simp only [Range.Has] at hx
  cases op
  · simp only [Un.range,Un.eval,Range.Has]; omega
  · simp only [Un.range,Un.eval]
    split
    · rw [flag,ite_eq_left (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    split
    · rw [flag,ite_eq_right (by omega)]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact Range.bit_has _

variable [H : Hash] {ρ : Val}

theorem Fact.range_has (wf : ρ.WF) {f : Fact} (h : f.holds ρ) (t : W) :
    (f.range t).Has (t.den ρ) := by
  have small := W.den_lt wf t
  have all := Range.full_has small
  unfold Fact.range
  split
  · next x n b =>
    split
    · next e =>
      subst e
      cases b
      · have h := (flag_zero _).mp h
        simp only [W.den] at h
        simp only [Bool.false_eq_true,↓reduceIte,Range.Has]; omega
      · have h := Classical.not_not.mp (mt (flag_zero _).mpr h)
        simp only [W.den] at h
        simp only [↓reduceIte,Range.Has]; omega
    · exact all
  · next n x b =>
    split
    · next e =>
      subst e
      cases b
      · have h := (flag_zero _).mp h
        simp only [W.den] at h
        simp only [Bool.false_eq_true,↓reduceIte,Range.Has]; omega
      · have h := Classical.not_not.mp (mt (flag_zero _).mpr h)
        simp only [W.den] at h
        simp only [↓reduceIte,Range.Has]; omega
    · exact all
  · next n x b _ =>
    split
    · next e =>
      subst e
      cases b
      · have h := (flag_zero _).mp h
        simp only [W.den] at h
        simp only [Bool.false_eq_true,↓reduceIte,Range.Has]; omega
      · have h := Classical.not_not.mp (mt (flag_zero _).mpr h)
        simp only [W.den] at h
        simp only [↓reduceIte,Range.Has]; omega
    · exact all
  · next x n b _ =>
    split
    · next e =>
      subst e
      cases b
      · have h := (flag_zero _).mp h
        simp only [W.den] at h
        simp only [Bool.false_eq_true,↓reduceIte,Range.Has]; omega
      · have h := Classical.not_not.mp (mt (flag_zero _).mpr h)
        simp only [W.den] at h
        simp only [↓reduceIte,Range.Has]; omega
    · exact all
  · next n x =>
    split
    · next e =>
      subst e
      have h := Classical.not_not.mp (mt (flag_zero _).mpr h)
      simp only [W.den] at h
      rw [← h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact all
  · next n x =>
    split
    · next e =>
      obtain ⟨rfl,small'⟩ := e
      have n_ : n % modulus = n := Nat.mod_eq_of_lt (Nat.lt_trans small' (by decide))
      simp only [Fact.holds,W.den,Bin.eval,n_,Nat.shiftRight_eq_div_pow] at h
      have := Nat.lt_of_div_eq_zero (Nat.two_pow_pos n) h
      exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt this⟩
    · exact all
  · next x _ _ _ _ _ =>
    split
    · next e => subst e; rw [show x.den ρ = 0 from h]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact all
  · exact all

theorem W.clipped_le {t u : W} {m : Nat} (h : t.clipped u = some m) : u.den ρ ≤ m := by
  unfold clipped at h
  split at h
  · split at h
    · cases h; rw [W.den,W.den,Bin.eval]; exact Nat.and_le_left
    · cases h
  · split at h
    · cases h; rw [W.den,W.den,Bin.eval]; exact Nat.and_le_right
    · cases h
  · cases h

theorem Fact.clip_has (wf : ρ.WF) {f : Fact} (h : f.holds ρ) (t : W) : (f.clip t).Has (t.den ρ) := by
  have all := Range.full_has (W.den_lt wf t)
  have both {a b : W} (e : a.den ρ = b.den ρ) :
      (if a = t then (match W.clipped t b with | some m => (0,m) | none => Range.full)
        else if b = t then (match W.clipped t a with | some m => (0,m) | none => Range.full) else Range.full).Has (t.den ρ) := by
    split
    · next is =>
      subst is
      split
      · next c => exact ⟨Nat.zero_le _,e ▸ W.clipped_le c⟩
      · exact all
    split
    · next is =>
      subst is
      split
      · next c => exact ⟨Nat.zero_le _,e ▸ W.clipped_le c⟩
      · exact all
    · exact all
  unfold clip
  split
  · exact both (Classical.not_not.mp (mt (flag_zero _).mpr h))
  · next a b =>
    refine both ?_
    have la := W.den_lt wf a
    have lb := W.den_lt wf b
    simp only [Fact.holds,W.den,Bin.eval] at h
    revert h la lb
    generalize a.den ρ = x
    generalize b.den ρ = y
    unfold modulus
    intro h la lb
    omega
  · exact all

omit H in
theorem Range.skip_has {r : Range} {n x : Nat} (h : r.Has x) (ne : x ≠ n) : (r.skip n).Has x := by
  unfold skip; unfold Has at *
  split
  · dsimp only; omega
  split
  · dsimp only; omega
  · exact h

theorem Fact.without_has {f : Fact} (h : f.holds ρ) {t : W} {r : Range} (hr : r.Has (t.den ρ)) :
    (f.without t r).Has (t.den ρ) := by
  unfold without
  split
  · next n x =>
    split
    · next e =>
      subst e
      refine Range.skip_has hr fun e => ?_
      have h := (flag_zero _).mp h
      simp only [W.den] at h
      exact h e.symm
    · exact hr
  · next x =>
    split
    · next e => subst e; exact Range.skip_has hr h
    · exact hr
  · exact hr

theorem W.range_has (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) (n : Nat)
    (t : W) : (t.range path n).Has (t.den ρ) := by
  induction n generalizing t with
  | zero => exact Range.full_has (W.den_lt wf t)
  | succ n ih =>
    have all := Range.full_has (W.den_lt wf t)
    have go : ∀ (fs : List Fact) (r : Range), (∀ f ∈ fs, f.holds ρ) → r.Has (t.den ρ) →
        (fs.foldr (fun f r => f.without t ((r.meet (f.range t)).meet (f.clip t))) r).Has (t.den ρ) := by
      intro fs
      induction fs with
      | nil => intro r _ h; exact h
      | cons f fs ih =>
        intro r hf h
        have hold := hf f List.mem_cons_self
        exact Fact.without_has hold
          (Range.meet_has (Range.meet_has (ih r (fun g m => hf g (List.mem_cons_of_mem _ m)) h) (Fact.range_has wf hold t))
            (Fact.clip_has wf hold t))
    rw [W.range]
    refine go path _ holds ?_
    unfold W.shape
    split
    · rw [W.den]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [W.den]; exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt ρ.frame.sender.isLt⟩
    · rw [W.den]; exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt ρ.frame.owner.isLt⟩
    · next b =>
      cases b with
      | data => rw [W.den]; exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt wf.short⟩
      | reply i => rw [W.den]; exact ⟨Nat.zero_le _,Nat.le_sub_one_of_lt (wf.heard i)⟩
      | _ => exact all
    · rw [W.den]; exact Un.range_has _ (ih _)
    · rw [W.den]; exact Bin.range_has _ (ih _) (ih _) (W.den_lt wf _) (W.den_lt wf _)
    · next _ _ m =>
      rw [W.den]
      refine ⟨Nat.zero_le _,?_⟩
      split
      · exact Nat.zero_le _
      · next pos => exact Nat.le_trans (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero pos))) (Nat.sub_le_sub_right (ih m).2 1)
    · next a b m =>
      rw [W.den]
      have ha := (ih a).2
      have hb := (ih b).2
      have hm := (ih m).2
      split
      · next z =>
        have zero : a.den ρ * b.den ρ = 0 := by
          rcases z with z | z
          · rw [Nat.eq_zero_of_le_zero (Nat.le_trans ha (Nat.le_of_eq z)),Nat.zero_mul]
          · rw [Nat.eq_zero_of_le_zero (Nat.le_trans hb (Nat.le_of_eq z)),Nat.mul_zero]
        rw [zero,Nat.zero_mod]
        split <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      · refine ⟨Nat.zero_le _,?_⟩
        split
        · exact Nat.zero_le _
        · next pos => exact Nat.le_trans (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero pos))) (Nat.sub_le_sub_right hm 1)
    · next c a b =>
      rw [W.den]
      have hc := ih c
      have ha := ih a
      have hb := ih b
      dsimp only
      simp only [Range.Has] at hc
      split
      · next z => rw [ite_eq_left (by omega)]; exact hb
      split
      · next z => rw [ite_eq_right (by omega)]; exact ha
      split
      · exact ⟨Nat.le_trans (Nat.min_le_right _ _) hb.1,Nat.le_trans hb.2 (Nat.le_max_right _ _)⟩
      · exact ⟨Nat.le_trans (Nat.min_le_left _ _) ha.1,Nat.le_trans ha.2 (Nat.le_max_left _ _)⟩
    · next i =>
      split
      · next w e =>
        obtain ⟨f,mem,hit⟩ := List.exists_of_findSome?_eq_some e
        have := holds f mem
        split at hit
        · split at hit <;> cases hit
          next e => subst e; rw [W.den,show ρ.var _ = _ from this]; exact ih _
        · contradiction
      · exact all
    · exact all

/-! ### Branch conditions -/

def W.equal (a b : W) : W :=
  match b with
  | .lit _ => .bin .eq b a
  | _ => .bin .eq a b

/-- One form per comparison. The flag tells whether the sense is preserved. -/
def W.cond : W → W × Bool
  | .un .iszero a => (a.cond.1,!a.cond.2)
  | .bin .xor a b | .bin .sub a b => (a.equal b,false)
  | .bin .eq a b => (a.equal b,true)
  | .bin .gt a b => (.bin .lt b a,true)
  | w => (w,true)

theorem W.equal_den (ρ : Val) (a b : W) : (a.equal b).den ρ = 0 ↔ a.den ρ ≠ b.den ρ := by
  unfold equal
  split
  · rw [den]; exact (flag_zero _).trans (not_congr eq_comm)
  · rw [den]; exact flag_zero _

omit H in
theorem xor_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using this
  · rintro rfl; exact Nat.xor_self _

omit H in
private theorem sub_zero {x y : Nat} (hx : x < modulus) (hy : y < modulus) :
    (x+modulus-y)%modulus = 0 ↔ x = y := by
  constructor
  · intro h
    by_cases le : y ≤ x
    · rw [show x+modulus-y = x-y+modulus by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    rw [Nat.add_sub_cancel_left,Nat.mod_self]

theorem W.cond_den (wf : ρ.WF) (w : W) :
    w.den ρ ≠ 0 ↔ (if w.cond.2 then w.cond.1.den ρ ≠ 0 else w.cond.1.den ρ = 0) := by
  fun_induction cond with
  | case1 a ih =>
    simp only [den,Un.eval,flag]
    cases e : a.cond.2 <;> simp only [e,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false] at ih ⊢ <;>
      by_cases z : a.den ρ = 0 <;> simp_all
  | case2 a b =>
    simp only [Bool.false_eq_true,↓reduceIte,equal_den,den,Bin.eval,ne_eq,xor_zero]
  | case3 a b =>
    simp only [Bool.false_eq_true,↓reduceIte,equal_den,den,Bin.eval,ne_eq,
      sub_zero (den_lt wf a) (den_lt wf b)]
  | case4 a b =>
    simp only [↓reduceIte,ne_eq,equal_den,Classical.not_not,den,Bin.eval,flag_zero]
  | case5 a b => simp only [↓reduceIte,den,Bin.eval,flag_zero,ne_eq,gt_iff_lt]
  | case6 => simp only [↓reduceIte]

/-- The term without the summands that the path makes zero. -/
def W.bare (path : List Fact) : W → W
  | .bin .add a b => if (b.range path 8).2 = 0 then a.bare path else if (a.range path 8).2 = 0 then b.bare path else .bin .add a b
  | w => w

theorem W.bare_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) (w : W) : (w.bare path).den ρ = w.den ρ := by
  fun_induction W.bare path w with
  | case1 a b zero ih =>
    have := (b.range_has wf holds 8).2
    rw [ih,den,Bin.eval,show b.den ρ = 0 by omega,Nat.add_zero,Nat.mod_eq_of_lt (den_lt wf a)]
  | case2 a b _ zero ih =>
    have := (a.range_has wf holds 8).2
    rw [ih,den,Bin.eval,show a.den ρ = 0 by omega,Nat.zero_add,Nat.mod_eq_of_lt (den_lt wf b)]
  | case3 => rfl
  | case4 => rfl

/-- A term compared with itself, up to summands that the path makes zero. -/
def W.itself (path : List Fact) : W → Option Bool
  | .bin .lt a b | .bin .gt a b => if a.bare path = b.bare path then some false else none
  | .bin .eq a b => if a.bare path = b.bare path then some true else none
  | _ => none

theorem W.itself_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {c : W} {b : Bool}
    (h : c.itself path = some b) : (Fact.test c b).holds ρ := by
  unfold itself at h
  split at h
  all_goals first
    | (split at h
       · next same =>
         cases h
         have := congrArg (W.den ρ) same
         rw [bare_den wf holds,bare_den wf holds] at this
         simp only [Fact.holds,den,Bin.eval,flag,this]
         simp
       · cases h)
    | cases h

/-- The value of a condition where the path already determines it. -/
def W.decided (path : List Fact) (c : W) : Option Bool :=
  if .test c true ∈ path then some true else
  if .test c false ∈ path then some false else
  match c.itself path with
  | some b => some b
  | none =>
  let r := c.range path 8
  if r.2 = 0 then some false else if r.1 ≠ 0 then some true else none

theorem W.decided_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {c : W}
    {b : Bool} (h : c.decided path = some b) : (Fact.test c b).holds ρ := by
  have r := c.range_has wf holds 8
  unfold decided at h
  split at h
  · next m => cases h; exact holds _ m
  split at h
  · next m => cases h; exact holds _ m
  split at h
  · next b' same => cases h; exact W.itself_den wf holds same
  dsimp only at h
  split at h
  · next z => cases h; have := r.2; rw [z] at this; exact Nat.le_zero.mp this
  split at h
  · next z => cases h; have := r.1; simp only [Fact.holds]; omega
  · contradiction

/-! ### Reading through pending writes -/

/-- An index and what a disjunction joins with it: the key of a table with small indices. -/
def W.indexed : W → W × Nat
  | .bin .or (.lit m) x | .bin .or x (.lit m) => (x,m % modulus)
  | w => (w,0)

theorem W.indexed_den (a : W) : a.den ρ = a.indexed.1.den ρ ||| a.indexed.2 := by
  unfold indexed; split
  · simp only [den,Bin.eval]; exact Nat.or_comm ..
  · simp only [den,Bin.eval]
  · exact (Nat.or_zero _).symm

/-- Whether the path has passed the test that two keys, or their indices, differ. -/
def W.unlike (path : List Fact) (a b : W) : Bool :=
  let (x,m) := a.indexed; let (y,n) := b.indexed
  m = n ∧ (.test (W.equal x y) false ∈ path ∨ .test (W.equal y x) false ∈ path) ∧
    (let c := (max (x.range path 8).2 (y.range path 8).2).log2+1
     m % 2^c = 0 ∧ (x.range path 8).2 < 2^c ∧ (y.range path 8).2 < 2^c)

theorem W.unlike_ne (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {a b : W}
    (h : a.unlike path b = true) : a.den ρ ≠ b.den ρ := by
  have x := a.indexed.1.range_has wf holds 8
  have y := b.indexed.1.range_has wf holds 8
  simp only [unlike,decide_eq_true_eq] at h
  obtain ⟨same,test,free,hx,hy⟩ := h
  have ne : a.indexed.1.den ρ ≠ b.indexed.1.den ρ := by
    rcases test with t | t
    · exact (equal_den ρ ..).mp (by simpa only [Fact.holds] using holds _ t)
    · exact ((equal_den ρ ..).mp (by simpa only [Fact.holds] using holds _ t)).symm
  simp only [Range.Has] at x y
  intro e
  rw [a.indexed_den,b.indexed_den,← same] at e
  have low {n : Nat} (lt : n < 2^((max (a.indexed.1.range path 8).2 (b.indexed.1.range path 8).2).log2+1)) :
      (n ||| a.indexed.2) % 2^((max (a.indexed.1.range path 8).2 (b.indexed.1.range path 8).2).log2+1) = n := by
    rw [Nat.or_mod_two_pow,free,Nat.or_zero,Nat.mod_eq_of_lt lt]
  exact ne ((low (Nat.lt_of_le_of_lt x.2 hx)).symm.trans ((congrArg (· % _) e).trans (low (Nat.lt_of_le_of_lt y.2 hy))))

/-- The slot of a record and the number of the word in it. -/
def W.inRecord : W → W × Nat
  | .bin .xor a (.lit k) | .bin .xor (.lit k) a => (a,k % modulus)
  | w => (w,0)

theorem W.inRecord_den (w : W) : w.den ρ = w.inRecord.1.den ρ ^^^ w.inRecord.2 := by
  unfold inRecord; split
  · rfl
  · exact Nat.xor_comm ..
  · exact (Nat.xor_zero _).symm

/-- Different storage keys. Nothing is assumed about a hash: its forced bit
alone separates it from a direct slot. Two words of one record differ whatever its slot is. -/
def W.apart (path : List Fact) (a b : W) : Bool :=
  let x := a.range path 8; let y := b.range path 8
  x.2 < y.1 || y.2 < x.1 || (a.inRecord.1 = b.inRecord.1 && a.inRecord.2 != b.inRecord.2) || a.unlike path b

theorem W.apart_ne (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {a b : W}
    (h : a.apart path b = true) : a.den ρ ≠ b.den ρ := by
  have x := a.range_has wf holds 8
  have y := b.range_has wf holds 8
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · simp only [Range.Has] at x y
    omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq] at h
    intro same
    rw [a.inRecord_den,b.inRecord_den,h.1] at same
    refine h.2 ?_
    have := congrArg (b.inRecord.1.den ρ ^^^ ·) same
    simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using this
  · exact W.unlike_ne wf holds h

/-- The number that a fact of the path gives this term, or the term itself. -/
def W.settled (path : List Fact) (w : W) : W :=
  (path.findSome? fun
    | .test (.bin .eq a (.lit n)) true => if a = w then some (.lit n) else none
    | .blank => match w with | .sel 0 _ => some (.lit 0) | _ => none
    | _ => none).getD w

theorem W.settled_den {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) (w : W) : (w.settled path).den ρ = w.den ρ := by
  unfold settled
  cases h : path.findSome? _ with
  | none => rfl
  | some v =>
    obtain ⟨x,mem,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    · next a n =>
      split at h
      · next same =>
        cases h
        subst same
        have here := holds _ mem
        change flag (a.den ρ = (W.lit n).den ρ) ≠ 0 at here
        by_cases e : a.den ρ = (W.lit n).den ρ
        · exact e.symm
        · exact absurd (if_neg e) here
      · cases h
    · split at h
      · cases h
        exact (holds _ mem _).symm
      · cases h
    · cases h

/-- `base` reads the store below the listed writes. An undecided key
comparison becomes an explicit choice in the resulting term. -/
def Writes.load (path : List Fact) (base : W → W) (k : W) : Writes → W
  | [] => base k
  | (key,v) :: r =>
    if k = key then v else
    if k.apart path key then load path base k r
    else .mkIte (.mkBin .eq k key) v (load path base k r)

theorem Writes.load_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ)
    (base : W → W) (f : Nat → Nat) (h : ∀ k, (base k).den ρ = f (k.den ρ)) (k : W) (ws : Writes) :
    (ws.load path base k).den ρ = ws.over ρ f (k.den ρ) := by
  induction ws with
  | nil => exact h k
  | cons w r ih =>
    obtain ⟨key,v⟩ := w
    simp only [load,over]
    split
    · next e => subst e; rw [ite_eq_left rfl]
    split
    · next ne => rw [ih,ite_eq_right (W.apart_ne wf holds ne)]
    · rw [W.mkIte_den,W.mkBin_den,ih]
      simp only [Bin.eval,flag]
      by_cases e : k.den ρ = key.den ρ <;> simp [e]

theorem named_den {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {i : Nat} {w : W} (e : named path i = some w) :
    ρ.var i = w.den ρ := by
  obtain ⟨f,mem,hit⟩ := List.exists_of_findSome?_eq_some e
  have := holds f mem
  split at hit
  · split at hit <;> cases hit
    next e => subst e; exact this
  · contradiction

/-- Consequences worth having as separate facts. A long condition has a name on the stack, and so may a part of it:
the consequences are those of what the name stands for. `path` holds the names, the number bounds the depth. -/
def Fact.parts (path : List Fact) : Nat → Fact → List Fact
  | n+1, .test (.bin .or a b) false =>
    .test a.cond.1 (!a.cond.2) :: .test b.cond.1 (!b.cond.2) ::
      (Fact.parts path n (.test a false) ++ Fact.parts path n (.test b false))
  -- one test that several words are short
  | n+1, .test (.bin .shr k (.bin .or a b)) false =>
    .test (W.bin .shr k a).cond.1 (!(W.bin .shr k a).cond.2) :: .test (W.bin .shr k b).cond.1 (!(W.bin .shr k b).cond.2) ::
      (Fact.parts path n (.test (.bin .shr k a) false) ++ Fact.parts path n (.test (.bin .shr k b) false))
  | n+1, .test (.var i) b => match named path i with
    | some w => Fact.parts path n (.test w.cond.1 (b == w.cond.2))
    | none => []
  | _, _ => []

theorem Fact.test_cond (wf : ρ.WF) {w : W} (h : w.den ρ = 0) :
    (Fact.test w.cond.1 (!w.cond.2)).holds ρ := by
  have := w.cond_den wf
  cases e : w.cond.2 <;> simp only [e,Bool.false_eq_true,↓reduceIte,Bool.not_true,Bool.not_false,Fact.holds] at this ⊢
  · exact fun z => (this.mpr z) h
  · exact Classical.not_not.mp fun z => (this.mpr z) h

theorem Fact.parts_holds (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {n : Nat} {f : Fact}
    (h : f.holds ρ) : ∀ g ∈ f.parts path n, g.holds ρ := by
  fun_induction parts with
  | case1 n a b ha hb =>
    simp only [Fact.holds,W.den,Bin.eval,Nat.or_eq_zero_iff] at h
    intro g mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | rfl | mem | mem
    · exact test_cond wf h.1
    · exact test_cond wf h.2
    · exact ha h.1 g mem
    · exact hb h.2 g mem
  | case2 n k a b ha hb =>
    simp only [Fact.holds,W.den,Bin.eval,Nat.shiftRight_or_distrib,Nat.or_eq_zero_iff] at h
    intro g mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl | rfl | mem | mem
    · exact test_cond wf h.1
    · exact test_cond wf h.2
    · exact ha h.1 g mem
    · exact hb h.2 g mem
  | case3 n i b w e ih =>
    refine ih ?_
    have c := w.cond_den wf
    have v : (W.var i).den ρ = w.den ρ := by rw [W.den]; exact named_den holds e
    cases b <;> cases s : w.cond.2 <;> simp only [s,Fact.holds,Bool.false_eq_true,↓reduceIte,v] at c h ⊢ <;> simp_all
  | case4 => intro g mem; cases mem
  | case5 => intro g mem; cases mem

/-! ### Operands that have to be numbers -/

/-- The number that the path condition leaves for a word. -/
def W.known (path : List Fact) (w : W) : Option Nat :=
  match w with
  | .lit n => some (n % modulus)
  | _ => let r := w.range path 8; if r.1 = r.2 then some r.1 else none

theorem W.known_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {w : W} {n : Nat}
    (h : w.known path = some n) : w.den ρ = n := by
  unfold known at h
  split at h
  · cases h; rw [den]
  · have r := w.range_has wf holds 8
    simp only [Option.ite_none_right_eq_some,Option.some.injEq] at h
    simp only [Range.Has] at r
    omega

/-- A word with more possible values is not taken apart. -/
def variety : Nat := 256

/-- A question that brings `w` nearer to a number, if it has few possible values: which one of two words it is, or
whether it is the least number that the path still allows. Every answer makes the interval smaller, so the last number
needs no question. Nothing depends on the choice, since both answers are followed. -/
def W.split (path : List Fact) (many : Nat := variety) : Nat → W → Option W
  | 0, _ => none
  | n+1, w =>
    let r := w.range path 8
    if r.1 = r.2 then none else
    let part := match w with
      | .bin _ a b => match split path many n a with
        | some q => some q
        | none => split path many n b
      | .un _ a => split path many n a
      | .ite c .. => some c
      | .var i => match named path i with
        | some x => split path many n x
        | none => none
      | _ => none
    match part with
    | some q => some q
    | none => if r.2-r.1 < many then some (.bin .eq (.lit r.1) w) else none

end Hence.Core.Exec
