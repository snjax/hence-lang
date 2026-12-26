import Hence.Core.Exec.Range

/-! Bit fields of machine words. Code that keeps several values in one storage word reads each of them with a shift and a
mask, and writes one of them between the old bits of the others. `W.slice` finds the value that some bits of a word stand
for, whatever masks and shifts the code has used. -/
namespace Hence.Core.Exec
open EVM World

/-- What a loaded word consists of: at which bit a value begins, how many bits it has, and the value. -/
abbrev Slices := List (Nat × Nat × W)

/-- The lowest `n` bits. -/
def ones (n : Nat) : Nat := 2^n - 1

/-- The exponent of a power of two. -/
def power? (n : Nat) : Option Nat := if 2^n.log2 = n then some n.log2 else none

/-- `n` bits of `m` from bit `s` on. -/
def part (s n m : Nat) : Nat := m >>> s % 2^n

def Slices.mask (l : Slices) : Nat := l.foldr (fun (s,n,_) m => ones n <<< s ||| m) 0

section
variable (cells : W → Option Slices) (led : List Nat) (path : List Fact)

/-- What a name stands for, if masks and shifts lead from there to a loaded word. Other names stay as they are. -/
def through (i : Nat) : Option W := if led.contains i then named path i else none

/-- The bits of a word that can be one. -/
def W.bits : Nat → W → Nat
  | 0, _ => ones 256
  | k+1, w => match cells w with
    | some l => l.mask
    | none => match w with
      | .lit m => m % modulus
      | .bin .and a b => a.bits k &&& b.bits k
      | .bin .or a b | .bin .xor a b => a.bits k ||| b.bits k
      | .ite _ a b => a.bits k ||| b.bits k
      | .bin .shl (.lit m) a => if m % modulus < 256 then (a.bits k <<< (m % modulus)) % 2^256 else 0
      | .bin .shr (.lit m) a => a.bits k >>> (m % modulus)
      | .var i => match through led path i with
        | some v => v.bits k
        | none => ones (((W.var i).range path 8).2.log2+1)
      | w => ones ((w.range path 8).2.log2+1)

/-- `n` bits of a word from bit `s` on, without any knowledge about them. -/
def W.carve (k s n : Nat) (w : W) : W :=
  let b := w.bits cells led path k
  let moved := if s = 0 then w else .bin .shr (.lit s) w
  if b >>> s < 2^n then moved else .bin .and moved (.lit (ones n))

def W.orr : W → W → W
  | .lit 0, b => b
  | a, .lit 0 => a
  | a, b => .bin .or a b

def W.shifted (s : Nat) : W → W
  | .lit 0 => .lit 0
  | a => if s = 0 then a else .bin .shl (.lit s) a

/-- The values that lie between the bits `s` and `s+n`, if none lies there in part. -/
def Slices.between (s n : Nat) : Slices → Option W
  | [] => some (.lit 0)
  | (t,m,w) :: l => match Slices.between s n l with
    | none => none
    | some r =>
      if t+m ≤ s ∨ s+n ≤ t then some r
      else if s ≤ t ∧ t+m ≤ s+n then some (W.orr (w.shifted (t-s)) r)
      else none

/-- The blocks of ones in a mask: where each begins and how long it is. -/
def runs : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | k+1, at_, m =>
    if m = 0 then [] else
    if m % 2 = 0 then
      let z := ((m ^^^ (m-1)).log2)
      runs k (at_+z) (m >>> z)
    else
      let z := ((m ^^^ (m+1)).log2)
      (at_,z) :: runs k (at_+z) (m >>> z)

/-- The blocks of `n` bits of a mask, if they are few. -/
def blocks (n m : Nat) : Option (List (Nat × Nat)) :=
  let l := runs 16 0 m
  if l.length ≤ 6 ∧ (∀ x ∈ l, 0 < x.2 ∧ x.1+x.2 ≤ n) ∧ l.foldr (fun x r => ones x.2 <<< x.1 ||| r) 0 = m then some l else none

/-- `n` bits from bit `s` on of the word that is `a`, cut by the mask `m`. -/
def W.masked (go : Nat → Nat → W → W) (s n m : Nat) (a : W) : W :=
  let m := part s n m
  match blocks n m with
  | some l => l.foldr (fun x r => ((go (s+x.1) x.2 a).shifted x.1).orr r) (.lit 0)
  | none => .bin .and (go s n a) (.lit m)

/-- `n` bits from bit `s` on of the word that is `a`, shifted by `m` bits. `go` cuts bits out of `a`. -/
def W.raised (go : Nat → Nat → W → W) (s n m : Nat) (a : W) : W :=
  if m ≤ s then go (s-m) n a
  else if m < s+n then (go 0 (s+n-m) a).shifted (m-s)
  else .lit 0

/-- The same for a word that is `a` without its lowest `m` bits. -/
def W.lowered (go : Nat → Nat → W → W) (s n m : Nat) (a : W) : W :=
  if s+m < 256 then go (s+m) (min n (256-(s+m))) a else .lit 0

/-- `n` bits of a word from bit `s` on, where `s+n ≤ 256`. -/
def W.slice : Nat → Nat → Nat → W → W
  | 0, s, n, w => w.carve cells led path 0 s n
  | k+1, s, n, w =>
    if part s n (w.bits cells led path (k+1)) = 0 then .lit 0 else
    match cells w with
    | some l => (l.between s n).getD (w.carve cells led path (k+1) s n)
    | none => match w with
      | .bin .or a b => (W.slice k s n a).orr (W.slice k s n b)
      | .ite c a b => .mkIte c (W.slice k s n a) (W.slice k s n b)
      | .bin .and a (.lit m) | .bin .and (.lit m) a => W.masked (W.slice k) s n (m % modulus) a
      | .bin .shl (.lit m) a => W.raised (W.slice k) s n (m % modulus) a
      | .bin .mul (.lit m) a | .bin .mul a (.lit m) => match power? (m % modulus) with
        | some m => W.raised (W.slice k) s n m a
        | none => w.carve cells led path (k+1) s n
      | .bin .shr (.lit m) a => W.lowered (W.slice k) s n (m % modulus) a
      | .bin .div a (.lit m) => match power? (m % modulus) with
        | some m => W.lowered (W.slice k) s n m a
        | none => w.carve cells led path (k+1) s n
      | .var i => match through led path i with
        | some v => W.slice k s n v
        | none => w.carve cells led path (k+1) s n
      | w => w.carve cells led path (k+1) s n
end

variable [Hash] {ρ : Val}

/-- What the values of a loaded word have to fulfil. -/
def Slices.Are (l : Slices) (ρ : Val) (w : W) : Prop :=
  w.den ρ = l.foldr (fun (s,_,v) x => v.den ρ <<< s ||| x) 0 ∧ ∀ x ∈ l, x.2.2.den ρ < 2^x.2.1

omit [Hash] in
theorem ones_bit (n i : Nat) : (ones n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i

omit [Hash] in
/-- No bit is one outside of `m`. -/
theorem within_small {x m : Nat} (h : ∀ i, x.testBit i = true → m.testBit i = true) {n : Nat} (small : m < 2^n) : x < 2^n := by
  refine Nat.lt_pow_two_of_testBit x fun i le => Bool.eq_false_iff.mpr fun on => ?_
  have := h i on
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le))] at this
  cases this

omit [Hash] in
theorem small_ones {x n : Nat} (h : x < 2^n) (i : Nat) (on : x.testBit i = true) : (ones n).testBit i = true := by
  rw [ones_bit,decide_eq_true_eq]
  apply Classical.byContradiction
  intro no
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp no)))] at on
  cases on

theorem Slices.bit {l : Slices} {w : W} (h : l.Are ρ w) (i : Nat) :
    (w.den ρ).testBit i = l.any fun x => decide (x.1 ≤ i) && (x.2.2.den ρ).testBit (i-x.1) := by
  rw [h.1]
  clear h
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons,Nat.testBit_or,ih,List.any_cons,Nat.testBit_shiftLeft]

omit [Hash] in
theorem Slices.mask_bit (l : Slices) (i : Nat) :
    l.mask.testBit i = l.any fun x => decide (x.1 ≤ i) && decide (i-x.1 < x.2.1) := by
  induction l with
  | nil => simp [mask]
  | cons x l ih =>
    unfold mask at ih ⊢
    rw [List.foldr_cons,Nat.testBit_or,ih,List.any_cons,Nat.testBit_shiftLeft,ones_bit]

omit [Hash] in
theorem shr_testBit (s m i : Nat) : (m >>> s).testBit i = m.testBit (s+i) := Nat.testBit_shiftRight m

theorem W.shl_den (m : Nat) (a : W) (lt : m % modulus < 256) :
    (W.bin .shl (.lit m) a).den ρ = (a.den ρ <<< (m % modulus)) % modulus := by
  rw [W.den,W.den]; exact ite_eq_left lt

theorem W.shl_zero (m : Nat) (a : W) (ge : ¬ m % modulus < 256) : (W.bin .shl (.lit m) a).den ρ = 0 := by
  rw [W.den,W.den]; exact ite_eq_right ge

variable {cells : W → Option Slices} {led : List Nat} {path : List Fact}

theorem through_den (holds : ∀ f ∈ path, f.holds ρ) {i : Nat} {w : W} (e : through led path i = some w) : (W.var i).den ρ = w.den ρ := by
  unfold through at e
  split at e
  · rw [W.den]; exact named_den holds e
  · cases e

theorem W.bits_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (known : ∀ w l, cells w = some l → Slices.Are l ρ w)
    (k : Nat) : ∀ (w : W) (i : Nat), (w.den ρ).testBit i = true → (w.bits cells led path k).testBit i = true := by
  induction k with
  | zero => intro w i on; exact small_ones (W.den_lt wf w) i on
  | succ k ih =>
    intro w i on
    unfold W.bits
    split
    · next l e =>
      have are := known w l e
      rw [Slices.bit are,List.any_eq_true] at on
      obtain ⟨x,mem,on⟩ := on
      rw [Slices.mask_bit,List.any_eq_true]
      rw [Bool.and_eq_true] at on
      refine ⟨x,mem,Bool.and_eq_true _ _ ▸ ⟨on.1,?_⟩⟩
      have := small_ones (are.2 x mem) _ on.2
      rwa [ones_bit] at this
    split
    · rw [W.den] at on; exact on
    · next a b _ =>
      simp only [W.den,Bin.eval,Nat.testBit_and,Bool.and_eq_true] at on ⊢
      exact ⟨ih a i on.1,ih b i on.2⟩
    · next a b _ =>
      simp only [W.den,Bin.eval,Nat.testBit_or,Bool.or_eq_true] at on ⊢
      exact on.imp (ih a i) (ih b i)
    · next a b _ =>
      simp only [W.den,Bin.eval,Nat.testBit_xor,Nat.testBit_or,Bool.or_eq_true] at on ⊢
      cases x : (a.den ρ).testBit i with
      | true => exact .inl (ih a i x)
      | false => rw [x] at on; exact .inr (ih b i (by simpa using on))
    · next c a b _ =>
      simp only [W.den,Nat.testBit_or,Bool.or_eq_true] at on ⊢
      split at on
      · exact .inr (ih b i on)
      · exact .inl (ih a i on)
    · next m a _ =>
      by_cases lt : m % modulus < 256
      · rw [W.shl_den _ _ lt] at on
        rw [ite_eq_left lt]
        rw [show modulus = 2^256 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft] at on
        rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
        simp only [Bool.and_eq_true] at on ⊢
        exact ⟨on.1,on.2.1,ih a _ on.2.2⟩
      · rw [W.shl_zero _ _ lt,Nat.zero_testBit] at on; cases on
    · next m a _ =>
      simp only [W.den,Bin.eval,Nat.testBit_shiftRight] at on ⊢
      exact ih a _ on
    · next j _ =>
      split
      · next v e => rw [through_den holds e] at on; exact ih v i on
      · exact small_ones (Nat.lt_of_le_of_lt (W.range_has wf holds 8 _).2 Nat.lt_log2_self) i on
    · exact small_ones (Nat.lt_of_le_of_lt (W.range_has wf holds 8 _).2 Nat.lt_log2_self) i on

theorem W.bits_small (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (known : ∀ w l, cells w = some l → Slices.Are l ρ w)
    {k s n : Nat} {w : W} (h : w.bits cells led path k >>> s < 2^n) : w.den ρ >>> s < 2^n :=
  within_small (fun i on => by
    rw [shr_testBit] at on ⊢
    exact W.bits_den wf holds known k w _ on) h

theorem W.carve_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (known : ∀ w l, cells w = some l → Slices.Are l ρ w)
    (k s n : Nat) (w : W) (small : s < 256) (fits : n ≤ 256) : (w.carve cells led path k s n).den ρ = part s n (w.den ρ) := by
  have moved : (if s = 0 then w else .bin .shr (.lit s) w : W).den ρ = w.den ρ >>> s := by
    split
    · next z => rw [z,Nat.shiftRight_zero]
    · rw [W.den,W.den,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]; rfl
  unfold W.carve part
  dsimp only
  split
  · next h => rw [moved,Nat.mod_eq_of_lt (W.bits_small wf holds known h)]
  · rw [W.den,moved,W.den,Nat.mod_eq_of_lt]
    · exact Nat.and_two_pow_sub_one_eq_mod _ _
    · have := Nat.pow_le_pow_right (n := 2) (by decide) fits
      have := Nat.two_pow_pos n
      unfold ones modulus; omega

theorem W.orr_den (a b : W) : (a.orr b).den ρ = a.den ρ ||| b.den ρ := by
  unfold W.orr
  split
  · rw [W.den,Nat.zero_mod,Nat.zero_or]
  · rw [W.den,Nat.zero_mod,Nat.or_zero]
  · rfl

omit [Hash] in
theorem part_or (s n a b : Nat) : part s n (a ||| b) = part s n a ||| part s n b := by
  unfold part; rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

omit [Hash] in
theorem part_bit (s n m i : Nat) : (part s n m).testBit i = (decide (i < n) && m.testBit (s+i)) := by
  unfold part; rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

omit [Hash] in
theorem power_eq {n k : Nat} (h : power? n = some k) : n = 2^k := by
  unfold power? at h
  split at h
  · next e => cases h; exact e.symm
  · cases h

theorem W.shifted_den {s : Nat} {w : W} (small : s < 256) (fits : w.den ρ <<< s < modulus) : (w.shifted s).den ρ = w.den ρ <<< s := by
  unfold W.shifted
  split
  · rw [W.den,Nat.zero_mod,Nat.zero_shiftLeft]
  · split
    · next z => rw [z,Nat.shiftLeft_zero]
    · rw [W.den,W.den,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide)),Bin.eval,ite_eq_left small,Nat.mod_eq_of_lt fits]

omit [Hash] in
private theorem shift_small {v m d n : Nat} (h : v < 2^m) (le : d+m ≤ n) : v <<< d < 2^n := by
  rw [Nat.shiftLeft_eq]
  have : v * 2^d < 2^m * 2^d := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos d)
  rw [← Nat.pow_add] at this
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

theorem Slices.between_den {s n : Nat} (fits : s+n ≤ 256) : ∀ {l : Slices} {r : W},
    l.between s n = some r → (∀ x ∈ l, x.2.2.den ρ < 2^x.2.1) →
    r.den ρ = part s n (l.foldr (fun (s,_,v) x => v.den ρ <<< s ||| x) 0)
  | [], r, h, _ => by
    cases h
    unfold part
    rw [W.den,List.foldr_nil,Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_mod]
  | (t,m,w) :: l, r, h, small => by
    unfold between at h
    split at h
    · cases h
    next q e =>
    have rest := between_den fits e fun x mem => small x (List.mem_cons_of_mem _ mem)
    have here := small _ List.mem_cons_self
    dsimp only at here
    rw [List.foldr_cons,part_or,← rest]
    split at h
    · next out =>
      cases h
      have : part s n (w.den ρ <<< t) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [part_bit,Nat.testBit_shiftLeft,Nat.zero_testBit,Bool.eq_false_iff]
        intro on
        simp only [Bool.and_eq_true,decide_eq_true_eq] at on
        have := small_ones here _ on.2.2
        rw [ones_bit,decide_eq_true_eq] at this
        omega
      rw [this,Nat.zero_or]
    split at h
    · next inside =>
      cases h
      have low : w.den ρ <<< (t-s) < 2^n := shift_small here (by omega)
      rw [W.orr_den]
      by_cases z : m = 0
      · subst z
        have : w.den ρ = 0 := by simpa using here
        have zero : (w.shifted (t-s)).den ρ = 0 := by
          unfold W.shifted
          split
          · rw [W.den,Nat.zero_mod]
          split
          · exact this
          · rw [W.den,W.den,Bin.eval,this]; split <;> simp
        rw [zero,this]; unfold part; simp
      rw [W.shifted_den (by omega) (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))]
      refine congrArg (· ||| _) ?_
      unfold part
      rw [show t = (t-s)+s by omega,Nat.add_sub_cancel,Nat.shiftLeft_add,Nat.shiftLeft_shiftRight,Nat.mod_eq_of_lt low]
    · cases h

theorem W.masked_den {go : Nat → Nat → W → W} {s n m : Nat} (small : s < 256) (fits : s+n ≤ 256)
    (ih : ∀ s n w, s < 256 → s+n ≤ 256 → (go s n w).den ρ = part s n (w.den ρ)) (a : W) :
    (W.masked go s n m a).den ρ = part s n (a.den ρ &&& m) := by
  have both : part s n (a.den ρ &&& m) = part s n (a.den ρ) &&& part s n m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [part_bit,Nat.testBit_and]
    cases decide (i < n) <;> simp
  unfold W.masked
  dsimp only
  split
  · next l e =>
    unfold blocks at e
    dsimp only at e
    split at e
    · next ok =>
      cases e
      obtain ⟨_,ends,is⟩ := ok
      rw [both]
      generalize runs 16 0 (part s n m) = l at ends is ⊢
      rw [← is]
      clear is
      induction l with
      | nil => rw [List.foldr_nil,List.foldr_nil,W.den,Nat.zero_mod,Nat.and_zero]
      | cons x l rest =>
        have here := ends x List.mem_cons_self
        rw [List.foldr_cons,List.foldr_cons,W.orr_den,rest fun y mem => ends y (List.mem_cons_of_mem _ mem),Nat.and_or_distrib_left]
        refine congrArg (· ||| _) ?_
        have v := ih (s+x.1) x.2 a (by omega) (by omega)
        have lt : (go (s+x.1) x.2 a).den ρ < 2^x.2 := by rw [v]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        rw [W.shifted_den (by omega) (Nat.lt_of_lt_of_le (shift_small lt (Nat.le_refl _)) (Nat.pow_le_pow_right (by decide) (by omega))),v]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_shiftLeft,part_bit,Nat.testBit_and,part_bit,Nat.testBit_shiftLeft,ones_bit]
        by_cases ge : x.1 ≤ i
        · by_cases lt : i - x.1 < x.2
          · rw [decide_eq_true (show i ≥ x.1 from ge),decide_eq_true lt,decide_eq_true (show i < n by omega),show s+x.1+(i-x.1) = s+i by omega]
            simp
          · rw [decide_eq_false lt]; simp
        · rw [decide_eq_false (show ¬ i ≥ x.1 from ge)]; simp
    · cases e
  · have low : part s n m < modulus :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [both,W.den,ih _ _ _ small fits,W.den,Nat.mod_eq_of_lt low]
    rfl

theorem W.raised_den {go : Nat → Nat → W → W} {s n m : Nat} {a : W} {x : Nat} (small : s < 256) (fits : s+n ≤ 256)
    (ih : ∀ s n w, s < 256 → s+n ≤ 256 → (go s n w).den ρ = part s n (w.den ρ))
    (is : x = (a.den ρ <<< m) % modulus) : (W.raised go s n m a).den ρ = part s n x := by
  have bit (i : Nat) (lt : s+i < 256) : x.testBit (s+i) = (decide (s+i ≥ m) && (a.den ρ).testBit (s+i-m)) := by
    rw [is,show modulus = 2^256 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,decide_eq_true lt,Bool.true_and]
  unfold W.raised
  split
  · next le =>
    rw [ih _ _ _ (by omega) (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [part_bit,part_bit]
    by_cases lt : i < n
    · rw [bit i (by omega),decide_eq_true (show s+i ≥ m by omega),Bool.true_and,show s+i-m = s-m+i by omega]
    · rw [decide_eq_false lt,Bool.false_and,Bool.false_and]
  split
  · next far le =>
    have inner := ih 0 (s+n-m) a (by decide) (by omega)
    have low : (go 0 (s+n-m) a).den ρ < 2^(s+n-m) := by
      rw [inner]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [W.shifted_den (by omega) (Nat.lt_of_lt_of_le (shift_small low (Nat.le_refl _)) (Nat.pow_le_pow_right (by decide) (by omega))),inner]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftLeft,part_bit,part_bit]
    by_cases lt : i < n
    · rw [bit i (by omega),decide_eq_true lt,Bool.true_and,Nat.zero_add]
      by_cases ge : m-s ≤ i
      · rw [decide_eq_true ge,decide_eq_true (show i-(m-s) < s+n-m by omega),decide_eq_true (show s+i ≥ m by omega),
          show i-(m-s) = s+i-m by omega]; rfl
      · rw [decide_eq_false ge,decide_eq_false (show ¬ s+i ≥ m by omega)]; rfl
    · rw [decide_eq_false lt,Bool.false_and]
      by_cases ge : m-s ≤ i
      · rw [decide_eq_false (show ¬ i-(m-s) < s+n-m by omega),Bool.false_and,Bool.and_false]
      · rw [decide_eq_false ge,Bool.false_and]
  · next far no =>
    rw [W.den,Nat.zero_mod]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [part_bit,Nat.zero_testBit]
    by_cases lt : i < n
    · rw [bit i (by omega),decide_eq_false (show ¬ s+i ≥ m by omega),Bool.false_and,Bool.and_false]
    · rw [decide_eq_false lt,Bool.false_and]

theorem W.lowered_den (wf : ρ.WF) {go : Nat → Nat → W → W} {s n m : Nat} {a : W}
    (ih : ∀ s n w, s < 256 → s+n ≤ 256 → (go s n w).den ρ = part s n (w.den ρ)) :
    (W.lowered go s n m a).den ρ = part s n (a.den ρ >>> m) := by
  have lt := W.den_lt wf a
  have high (i : Nat) (le : 256 ≤ i) : (a.den ρ).testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))
  unfold W.lowered
  split
  · rw [ih _ _ _ (by omega) (by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [part_bit,part_bit,Nat.testBit_shiftRight,show m+(s+i) = s+m+i by omega]
    by_cases le : 256 ≤ s+m+i
    · rw [high _ le,Bool.and_false,Bool.and_false]
    · rw [show decide (i < min n (256-(s+m))) = decide (i < n) from decide_eq_decide.mpr (by omega)]
  · rw [W.den,Nat.zero_mod]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [part_bit,Nat.testBit_shiftRight,high _ (by omega),Bool.and_false,Nat.zero_testBit]

/-- The term stands for these bits. -/
theorem W.slice_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (known : ∀ w l, cells w = some l → Slices.Are l ρ w)
    (k : Nat) : ∀ (s n : Nat) (w : W), s < 256 → s+n ≤ 256 → (w.slice cells led path k s n).den ρ = part s n (w.den ρ) := by
  induction k with
  | zero => intro s n w small fits; exact W.carve_den wf holds known 0 s n w small (by omega)
  | succ k ih =>
    intro s n w small fits
    have cut := W.carve_den (led := led) wf holds known (k+1) s n w small (by omega)
    unfold W.slice
    split
    · next zero =>
      rw [W.den,Nat.zero_mod]
      apply Eq.symm
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit,Bool.eq_false_iff]
      intro on
      rw [part_bit,Bool.and_eq_true] at on
      have := congrArg (·.testBit i) zero
      simp only [part_bit,on.1,Bool.true_and,Nat.zero_testBit] at this
      rw [W.bits_den wf holds known _ w _ on.2] at this
      cases this
    split
    · next l e =>
      cases b : l.between s n with
      | none => exact cut
      | some r =>
        have are := known w l e
        rw [Option.getD_some,Slices.between_den fits b are.2,are.1]
    split
    · next a b _ => rw [W.orr_den,ih _ _ _ small fits,ih _ _ _ small fits,← part_or]; rfl
    · next c a b _ =>
      rw [W.mkIte_den,ih _ _ _ small fits,ih _ _ _ small fits,W.den]; split <;> rfl
    · next a m _ _ => exact W.masked_den small fits ih a
    · next m a _ _ _ =>
      rw [show (W.bin .and (.lit m) a).den ρ = a.den ρ &&& m % modulus by rw [Nat.and_comm]; rfl]
      exact W.masked_den small fits ih a
    · next m a _ _ =>
      by_cases lt : m % modulus < 256
      · exact W.raised_den small fits ih (W.shl_den m a lt)
      · rw [W.shl_zero _ _ lt]
        unfold W.raised
        rw [ite_eq_right (by omega),ite_eq_right (by omega),W.den]
        unfold part; simp
    · next m a _ _ =>
      split
      · next j e =>
        exact W.raised_den small fits ih (by simp only [W.den,Bin.eval]; rw [power_eq e,Nat.shiftLeft_eq,Nat.mul_comm])
      · exact cut
    · next a m _ _ =>
      split
      · next j e =>
        exact W.raised_den small fits ih (by simp only [W.den,Bin.eval]; rw [power_eq e,Nat.shiftLeft_eq])
      · exact cut
    · next m a _ => rw [W.lowered_den wf ih]; rfl
    · next a m _ _ =>
      split
      · next j e =>
        rw [W.lowered_den wf ih,Nat.shiftRight_eq_div_pow,← power_eq e]; rfl
      · exact cut
    · next j _ _ =>
      split
      · next v e => rw [ih _ _ _ small fits,through_den holds e]
      · exact cut
    · exact cut

end Hence.Core.Exec
