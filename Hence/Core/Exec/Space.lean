import Hence.Core.Exec.Range

/-! Reading and writing the symbolic memory at places that are not literals.

Compilers with a free memory pointer reserve room after room: first with literal offsets, and after the first copy of
unknown length at a sum of a word and a literal. Two places are compared by their words. For different words the
intervals of the path decide, and the usual way to round a length up to whole words. -/
namespace Hence.Core.Exec
open EVM

variable [H : Hash] {ρ : Val} {path : List Fact}

/-! ### Places -/

def peak (path : List Fact) : Option W → Nat
  | none => 0
  | some w => (w.range path 8).2

def foot (path : List Fact) : Option W → Nat
  | none => 0
  | some w => (w.range path 8).1

theorem peak_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (r : Option W) : rootDen ρ r ≤ peak path r := by
  cases r with
  | none => exact Nat.le_refl _
  | some w => exact (w.range_has wf holds 8).2

theorem foot_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (r : Option W) : foot path r ≤ rootDen ρ r := by
  cases r with
  | none => exact Nat.le_refl _
  | some w => exact (w.range_has wf holds 8).1

theorem rootDen_lt (wf : ρ.WF) (r : Option W) : rootDen ρ r < modulus := by
  cases r with
  | none => exact Nat.two_pow_pos 256
  | some w => exact W.den_lt wf w

def sumW : Option W → Option W → Option W
  | none, r | r, none => r
  | some a, some b => some (.bin .add a b)

theorem sumW_den (ρ : Val) (a b : Option W) (wf : ρ.WF) :
    rootDen ρ (sumW a b) = (rootDen ρ a + rootDen ρ b) % modulus := by
  cases a with
  | none =>
    have : sumW none b = b := by cases b <;> rfl
    rw [this]; simp only [rootDen,Nat.zero_add]
    exact (Nat.mod_eq_of_lt (rootDen_lt wf b)).symm
  | some a =>
    cases b with
    | none =>
      change W.den ρ a = (W.den ρ a + 0) % modulus
      rw [Nat.add_zero,Nat.mod_eq_of_lt (W.den_lt wf a)]
    | some b => simp only [sumW,rootDen,W.den,Bin.eval]

/-- What is left of a sum without one of its terms. `none` in it is zero. -/
def W.without (t : W) : W → Option (Option W)
  | .bin .add a b => if .bin .add a b = t then some none else match W.without t a with
    | some r => some (sumW r (some b))
    | none => (W.without t b).map (sumW (some a))
  | w => if w = t then some none else none

theorem W.without_den (wf : ρ.WF) (t : W) : ∀ {w : W} {r : Option W}, W.without t w = some r → w.den ρ = (rootDen ρ r + t.den ρ) % modulus := by
  have same {w : W} {r : Option W} (h : (if w = t then some none else none) = some r) : w.den ρ = (rootDen ρ r + t.den ρ) % modulus := by
    split at h <;> cases h
    next e => rw [e]; simp only [rootDen,Nat.zero_add]; exact (Nat.mod_eq_of_lt (W.den_lt wf t)).symm
  intro w
  induction w with
  | bin op a b ha hb =>
    intro r h
    cases op with
    | add =>
      rw [W.without] at h
      split at h
      · next e => cases h; rw [e]; simp only [rootDen,Nat.zero_add]; exact (Nat.mod_eq_of_lt (W.den_lt wf t)).symm
      split at h
      · next q e =>
        cases h
        rw [W.den,Bin.eval,ha e,sumW_den ρ _ _ wf]
        simp only [rootDen,Nat.mod_add_mod]
        congr 1; omega
      · obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [W.den,Bin.eval,hb e,sumW_den ρ _ _ wf]
        simp only [rootDen,Nat.add_mod_mod,Nat.mod_add_mod]
        congr 1; omega
    | _ => exact same h
  | _ => intro r h; exact same h

/-- A word as a root and a distance from it, without regard to an overflow. -/
def W.place : W → MemPos
  | .lit n => (none,n % modulus)
  | .bin .add a b => let x := a.place; let y := b.place; (sumW x.1 y.1,(x.2+y.2) % modulus)
  | .bin .sub a b =>
    let x := a.place; let y := b.place
    if y.2 ≤ x.2 ∧ y.1 = none then (x.1,x.2-y.2) else
    if y.2 ≤ x.2 ∧ y.1 = x.1 then (none,x.2-y.2) else
    match (if y.2 ≤ x.2 then x.1.bind fun w => y.1.bind (W.without · w) else none) with
    | some r => (r,x.2-y.2)
    | none => (some (.bin .sub a b),0)
  | w => (some w,0)

theorem W.place_den (wf : ρ.WF) (w : W) : w.den ρ = placeDen ρ w.place % modulus ∧ w.place.2 < modulus := by
  have atom (w : W) : w.den ρ = placeDen ρ (some w,0) % modulus ∧ (some w,0).2 < modulus :=
    ⟨(Nat.mod_eq_of_lt (W.den_lt wf w)).symm,Nat.two_pow_pos 256⟩
  induction w with
  | lit n =>
    refine ⟨?_,Nat.mod_lt _ (Nat.two_pow_pos 256)⟩
    change n % modulus = (0 + n % modulus) % modulus
    rw [Nat.zero_add,Nat.mod_mod]
  | bin op a b ha hb =>
    cases op with
    | add =>
      refine ⟨?_,Nat.mod_lt _ (Nat.two_pow_pos 256)⟩
      change (a.den ρ + b.den ρ) % modulus = (rootDen ρ (sumW a.place.1 b.place.1) + (a.place.2+b.place.2) % modulus) % modulus
      rw [sumW_den ρ _ _ wf,ha.1,hb.1]
      unfold placeDen
      simp only [Nat.add_mod_mod,Nat.mod_add_mod]
      congr 1; omega
    | sub =>
      have small := rootDen_lt wf a.place.1
      have lt := ha.2
      unfold W.place
      dsimp only
      split
      · next c =>
        refine ⟨?_,by dsimp only; omega⟩
        change (a.den ρ + modulus - b.den ρ) % modulus = (rootDen ρ a.place.1 + (a.place.2 - b.place.2)) % modulus
        have eb : b.den ρ = b.place.2 := by
          rw [hb.1]; unfold placeDen; rw [c.2]; simp only [rootDen,Nat.zero_add]; exact Nat.mod_eq_of_lt hb.2
        rw [ha.1,eb]; unfold placeDen
        generalize rootDen ρ a.place.1 = r at *
        generalize a.place.2 = x at *
        generalize b.place.2 = y at *
        unfold modulus at *; omega
      split
      · next c =>
        refine ⟨?_,by dsimp only; omega⟩
        change (a.den ρ + modulus - b.den ρ) % modulus = (0 + (a.place.2 - b.place.2)) % modulus
        rw [ha.1,hb.1]; unfold placeDen
        rw [c.2]
        generalize rootDen ρ a.place.1 = r at *
        generalize a.place.2 = x at *
        generalize b.place.2 = y at *
        unfold modulus at *; omega
      split
      · next r e =>
        split at e
        case isFalse => cases e
        next le =>
        obtain ⟨w,ew,e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨t,et,e⟩ := Option.bind_eq_some_iff.mp e
        have left := W.without_den wf t e
        refine ⟨?_,by dsimp only; omega⟩
        change (a.den ρ + modulus - b.den ρ) % modulus = (rootDen ρ r + (a.place.2 - b.place.2)) % modulus
        rw [ha.1,hb.1]; unfold placeDen
        rw [ew,et,show rootDen ρ (some w) = W.den ρ w from rfl,show rootDen ρ (some t) = W.den ρ t from rfl,left]
        have := W.den_lt wf t
        have lt' := hb.2
        generalize W.den ρ t = u at *
        generalize rootDen ρ r = q at *
        generalize a.place.2 = x at *
        generalize b.place.2 = y at *
        unfold modulus at *; omega
      · exact atom _
    | _ => exact atom _
  | _ => exact atom _

/-- A word, or what it is the name of. The executor names every product. -/
def W.unnamed (path : List Fact) : W → W
  | .var i => (named path i).getD (.var i)
  | w => w

theorem W.unnamed_den {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) (w : W) : (w.unnamed path).den ρ = w.den ρ := by
  unfold W.unnamed
  split
  · next i =>
    cases e : named path i with
    | none => rfl
    | some x => exact (named_den holds e).symm
  · rfl

/-- `m` and `x` of a product `m*x`. -/
def W.scaled : W → Option (Nat × W)
  | .bin .mul x (.lit m) => some (m % modulus,x)
  | .bin .mul (.lit m) x => some (m % modulus,x)
  | _ => none

theorem W.scaled_den {w x : W} {m : Nat} (h : w.scaled = some (m,x)) : w.den ρ = m*x.den ρ % modulus := by
  unfold W.scaled at h
  split at h <;> cases h
  · simp only [W.den,Bin.eval]; rw [Nat.mul_comm]
  · simp only [W.den,Bin.eval]

/-- `a`, `m` and `x` of a word `a + m*x`. So a code reads the entry `x` of a row. A sum as `x` belongs to several keys. -/
def W.rowed (path : List Fact) (w : W) : Option (Nat × Nat × W) :=
  match w.place with
  | (some r,a) => match (r.unnamed path).scaled with
    | some (m,x) => match x.unnamed path with
      | .bin .add _ _ => none
      | _ => some (a,m,x)
    | none => none
  | _ => none

theorem W.rowed_den (wf : ρ.WF) {path : List Fact} (holds : ∀ f ∈ path, f.holds ρ) {w : W} {a m : Nat} {x : W}
    (h : w.rowed path = some (a,m,x)) (top : a+m*x.den ρ < modulus) : w.den ρ = a+m*x.den ρ := by
  have at_ := (w.place_den wf).1
  unfold W.rowed at h
  split at h
  · next r b e =>
    split at h
    · next n y is =>
      split at h
      · cases h
      · cases h
        rw [at_,e]
        simp only [placeDen,rootDen]
        rw [← W.unnamed_den holds r,W.scaled_den is,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ a) top),
          Nat.add_comm,Nat.mod_eq_of_lt top]
    · cases h
  · cases h

/-- The places of a row that the path allows: the number of the first entry and how many follow, if there are few. -/
def W.span (path : List Fact) (x : W) : Option (Nat × List Nat) :=
  let r := x.range path 8
  if r.2-r.1 < variety then some (r.1,List.range (r.2-r.1+1)) else none

theorem W.span_has (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {x : W} {o : Nat} {ks : List Nat} (h : x.span path = some (o,ks)) :
    ∃ k ∈ ks, x.den ρ = o+k := by
  have ⟨low,high⟩ := x.range_has wf holds 8
  unfold W.span at h
  dsimp only at h
  split at h <;> cases h
  exact ⟨x.den ρ-(x.range path 8).1,List.mem_range.mpr (by omega),by omega⟩

/-- Zero or one, whatever is in it. -/
def W.flagged : W → Bool
  | .un .iszero _ | .bin .lt .. | .bin .gt .. | .bin .slt .. | .bin .sgt .. | .bin .eq .. => true
  | _ => false

theorem W.flagged_den {w : W} (h : w.flagged = true) : w.den ρ = 0 ∨ w.den ρ = 1 := by
  have bit (p : Prop) [Decidable p] : flag p = 0 ∨ flag p = 1 := by unfold flag; split <;> simp
  unfold W.flagged at h
  split at h <;> first | contradiction | (rw [W.den]; exact bit _)

/-- `x = (a ^ b)*c` or with `a` and `b` in the other order, where `c` is zero or one: then `x ^ b` is `a` or `b`. -/
def W.picked (d c : W) : W → Option W
  | .bin .xor a b => if c.flagged then if b = d then some (.ite c a b) else if a = d then some (.ite c b a) else none else none
  | _ => none

/-- `(a ^ b)*c ^ b`, a choice without a jump. Vyper writes the smaller one of two numbers this way, and so do many libraries. -/
def W.chosen (d : W) : W → Option W
  | .bin .mul p q => (W.picked d p q).orElse fun _ => W.picked d q p
  | _ => none

theorem W.picked_den (wf : ρ.WF) {d c x r : W} (h : W.picked d c x = some r) : r.den ρ = (c.den ρ * x.den ρ) % modulus ^^^ d.den ρ := by
  unfold W.picked at h
  split at h
  · next a b =>
    split at h
    case isFalse => cases h
    next one =>
    have small := Nat.xor_lt_two_pow (W.den_lt wf a) (W.den_lt wf b)
    have here : (W.bin .xor a b).den ρ = a.den ρ ^^^ b.den ρ := by rw [W.den,Bin.eval]
    rw [here]
    split at h
    · next e =>
      cases h; subst e; rw [W.den]
      rcases W.flagged_den (ρ := ρ) one with z | z <;> rw [z]
      · simp
      · rw [Nat.one_mul,Nat.mod_eq_of_lt small,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]; rfl
    split at h
    · next e =>
      cases h; subst e; rw [W.den]
      rcases W.flagged_den (ρ := ρ) one with z | z <;> rw [z]
      · simp
      · rw [Nat.one_mul,Nat.mod_eq_of_lt small,Nat.xor_comm (a.den ρ),Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]; rfl
    · cases h
  · cases h

theorem W.chosen_den (wf : ρ.WF) {d x r : W} (h : W.chosen d x = some r) : r.den ρ = x.den ρ ^^^ d.den ρ := by
  unfold W.chosen at h
  split at h
  · next p q =>
    rw [W.den,Bin.eval]
    rcases e : W.picked d p q with _ | s
    · rw [e] at h; rw [Nat.mul_comm]; exact W.picked_den wf h
    · rw [e] at h; cases h; exact W.picked_den wf e
  · cases h

/-- A difference in which everything cancels but one word or number. Compilers get a length back this way. -/
def W.cancel (w : W) : W :=
  match w with
  | .bin .sub .. => match w.place with
    | (none,n) => .lit n
    | (some r,0) => r
    | _ => w
  | _ => w

theorem W.cancel_den (wf : ρ.WF) (w : W) : w.cancel.den ρ = w.den ρ := by
  unfold W.cancel
  split
  · next a b =>
    have := W.place_den wf (.bin .sub a b)
    split
    · next n e =>
      rw [e] at this
      rw [this.1,W.den]
      exact (congrArg (· % modulus) (Nat.zero_add _)).symm
    · next r e =>
      rw [e] at this
      rw [this.1]
      exact (Nat.mod_eq_of_lt (W.den_lt wf r)).symm
    · rfl
  · rfl

/-- The place of an address that does not overflow. -/
def W.seat (path : List Fact) (w : W) : Option MemPos :=
  match w.known path with
  | some n => some (none,n)
  | none => let x := w.place; if peak path x.1 + x.2 < modulus then some x else none

theorem W.seat_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {w : W} {x : MemPos} (h : w.seat path = some x) :
    w.den ρ = placeDen ρ x := by
  unfold W.seat at h
  split at h
  · next n e => cases h; rw [W.known_den wf holds e]; exact (Nat.zero_add _).symm
  dsimp only at h
  split at h <;> cases h
  next small =>
  have := peak_le wf holds w.place.1
  rw [(w.place_den wf).1,Nat.mod_eq_of_lt]
  unfold placeDen; omega

/-- A length that is a number, also if it is written as a difference of two places. -/
def W.count (path : List Fact) (w : W) : Option Nat :=
  match w.known path with
  | some n => some n
  | none => match w.place with
    | (none,n) => some n
    | _ => none

theorem W.count_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {w : W} {n : Nat} (h : w.count path = some n) :
    w.den ρ = n := by
  unfold W.count at h
  split at h
  · next e => cases h; exact W.known_den wf holds e
  have := w.place_den wf
  split at h <;> cases h
  next e =>
  rw [e] at this
  rw [this.1]
  exact (congrArg (· % modulus) (Nat.zero_add _)).trans (Nat.mod_eq_of_lt this.2)

/-- A choice without a jump becomes one that says so. The product in it has a name by then. -/
def W.jumpless (path : List Fact) (w : W) : W :=
  match w with
  | .bin .xor a b => ((W.chosen b (a.unnamed path)).orElse fun _ => W.chosen a (b.unnamed path)).getD w
  | _ => w

theorem W.jumpless_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (w : W) : (w.jumpless path).den ρ = w.den ρ := by
  unfold W.jumpless
  split
  · next a b =>
    rcases e : W.chosen b (a.unnamed path) with _ | r
    · rcases e' : W.chosen a (b.unnamed path) with _ | r
      · rfl
      · change r.den ρ = _
        rw [W.chosen_den wf e',W.unnamed_den holds,W.den,Bin.eval,Nat.xor_comm]
    · change r.den ρ = _
      rw [W.chosen_den wf e,W.unnamed_den holds,W.den,Bin.eval]
  · rfl
/-- What a length was rounded up from. The value is more than this less 32. -/
def W.floor (path : List Fact) (w : W) : Option MemPos :=
  match w.unnamed path with
  | .bin .and x (.lit m) | .bin .and (.lit m) x => if m % modulus = modulus-32 then x.seat path else none
  | _ => none

omit H in
theorem and_floor {x : Nat} (h : x < modulus) : x ≤ (x &&& (modulus-32)) + 31 := by
  have e : x &&& (modulus-32) = x / 2^5 * 2^5 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow,show modulus - 32 = 2^256 - (2^5 - 1 + 1) from rfl,
      Nat.testBit_two_pow_sub_succ (by decide)]
    by_cases le : 5 ≤ i
    · by_cases lt : i < 256
      · have : Nat.testBit (2^5-1) i = false := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
        rw [this,decide_eq_true le,decide_eq_true lt,Nat.sub_add_cancel le]; simp
      · have : Nat.testBit x i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this,Nat.sub_add_cancel le,this]; simp
    · have : Nat.testBit (2^5-1) i = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      rw [this,decide_eq_false le]; simp
  rw [e]
  have := Nat.div_add_mod x (2^5)
  have := Nat.mod_lt x (show 0 < 2^5 by decide)
  omega

theorem W.floor_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {w : W} {x : MemPos} (h : w.floor path = some x) :
    placeDen ρ x ≤ w.den ρ + 31 := by
  rw [← w.unnamed_den holds]
  unfold W.floor at h
  split at h
  · next x' m e =>
    rw [e]
    split at h <;> try contradiction
    next mask =>
    rw [← W.seat_den wf holds h]
    simp only [W.den,Bin.eval]
    rw [mask]; exact and_floor (W.den_lt wf _)
  · next m x' e =>
    rw [e]
    split at h <;> try contradiction
    next mask =>
    rw [← W.seat_den wf holds h]
    simp only [W.den,Bin.eval]
    rw [mask,Nat.and_comm]; exact and_floor (W.den_lt wf _)
  · contradiction

/-- Follow aligned allocations back to a common root. Every mask discards at most 31 bytes.
`floor` checks each addition for overflow before exposing the next root. -/
def alignment (path : List Fact) (a : Option W) : Nat → W → Option (Nat × Nat)
  | 0, _ => none
  | k+1, w => match w.floor path with
    | some (r,c) =>
      if r = a then some (c,31) else
      match r with
      | some x => (alignment path a k x).map fun (p,q) => (p+c,q+31)
      | none => none
    | none => none

theorem alignment_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {a : Option W} {w : W} {k p q : Nat}
    (h : alignment path a k w = some (p,q)) : rootDen ρ a + p ≤ w.den ρ + q := by
  induction k generalizing w p q with
  | zero => contradiction
  | succ k ih =>
    rw [alignment] at h
    split at h
    · next r c e =>
      have step := W.floor_den wf holds e
      change rootDen ρ r + c ≤ w.den ρ + 31 at step
      split at h
      · next same => subst r; cases h; exact step
      split at h
      · next x _ =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨u,v⟩, sub, eq⟩ := h
        cases eq
        have := ih sub
        change x.den ρ + c ≤ w.den ρ + 31 at step
        omega
      · contradiction
    · contradiction
/-- `a + p ≤ b + q` for the pair `(p,q)`, where the intervals or the rounding of a length show it. -/
def nearStart (path : List Fact) (a : Option W) (b : W) : Nat × Nat :=
  let far := (foot path (some b),peak path a)
  match alignment path a 8 b with
  | some (p,q) => if foot path (some b) + q ≤ peak path a + p then (p,q) else far
  | none => far

/-- The pair that says more. -/
def ahead (x y : Nat × Nat) : Nat × Nat := if x.1 + y.2 < y.1 + x.2 then y else x

/-- The same for a sum: if one summand is far enough, then so is the sum. Room after room, compilers add up the lengths this way. -/
def sumStart (path : List Fact) (a : Option W) : W → Nat × Nat
  | .bin .add u v =>
    if some (.bin .add u v) = a then (0,0) else
    let near := nearStart path a (.bin .add u v)
    if peak path (some u) + peak path (some v) < modulus then
      let x := sumStart path a u
      let y := sumStart path a v
      ahead near (ahead (x.1 + foot path (some v),x.2) (y.1 + foot path (some u),y.2))
    else near
  | w => if some w = a then (0,0) else nearStart path a w

/-- `a + p ≤ b + q` for the pair `(p,q)`. -/
def headStart (path : List Fact) (a b : Option W) : Nat × Nat :=
  match a, b with
  | none, _ => (foot path b,0)
  | some _, none => (0,peak path a)
  | some _, some w => sumStart path a w

theorem nearStart_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (a : Option W) (b : W) :
    rootDen ρ a + (nearStart path a b).1 ≤ b.den ρ + (nearStart path a b).2 := by
  have far : rootDen ρ a + foot path (some b) ≤ b.den ρ + peak path a := by
    have : foot path (some b) ≤ b.den ρ := foot_le wf holds (some b)
    have := peak_le wf holds a
    omega
  unfold nearStart
  dsimp only
  split
  · next p q e =>
    split
    · exact alignment_le wf holds e
    · exact far
  · exact far

theorem ahead_le {k n : Nat} {x y : Nat × Nat} (h : k + x.1 ≤ n + x.2) (h' : k + y.1 ≤ n + y.2) :
    k + (ahead x y).1 ≤ n + (ahead x y).2 := by
  unfold ahead; split <;> assumption

theorem sumStart_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (a : Option W) (b : W) :
    rootDen ρ a + (sumStart path a b).1 ≤ b.den ρ + (sumStart path a b).2 := by
  fun_induction sumStart path a b with
  | case1 u v e => subst e; exact Nat.le_refl _
  | case2 u v _ near small x y hu hv =>
    have eq : (W.bin .add u v).den ρ = u.den ρ + v.den ρ := by
      have hu : u.den ρ ≤ _ := peak_le wf holds (some u)
      have hv : v.den ρ ≤ _ := peak_le wf holds (some v)
      simp only [W.den,Bin.eval]
      exact Nat.mod_eq_of_lt (by omega)
    have fu : foot path (some u) ≤ u.den ρ := foot_le wf holds (some u)
    have fv : foot path (some v) ≤ v.den ρ := foot_le wf holds (some v)
    refine ahead_le (nearStart_le wf holds a _) ?_
    rw [eq]
    refine ahead_le ?_ ?_
    · change _ + ((sumStart path a u).1 + _) ≤ _ + (sumStart path a u).2; omega
    · change _ + ((sumStart path a v).1 + _) ≤ _ + (sumStart path a v).2; omega
  | case3 u v => exact nearStart_le wf holds a _
  | case4 w _ e => subst e; exact Nat.le_refl _
  | case5 w => exact nearStart_le wf holds a _

theorem headStart_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) (a b : Option W) :
    rootDen ρ a + (headStart path a b).1 ≤ rootDen ρ b + (headStart path a b).2 := by
  cases a with
  | none => have := foot_le wf holds b; simp only [headStart,rootDen] at this ⊢; omega
  | some a =>
    cases b with
    | none => have := peak_le wf holds (some a); simp only [headStart,rootDen] at this ⊢; omega
    | some b => exact sumStart_le wf holds _ b

/-! ### Reading and writing -/

/-- The memory of a symbolic state. -/
structure Space where
  mem : Mem
  high : List Room := []
  loose : Bool := false
  deriving DecidableEq, Repr

def Space.end_ (sp : Space) : MemPos := lastPos sp.mem sp.high

def Space.Is (ρ : Val) (sp : Space) (b : Bytes) : Prop := Lay ρ sp.mem sp.high sp.loose b

/-- These bytes stand before the end of one of the parts. -/
def covered (m : Mem) (x : MemPos) (n : Nat) : List Room → Bool
  | [] => x.1 = none ∧ x.2 + n ≤ m.size
  | r :: rs => (x.1 = r.root ∧ x.2 + n ≤ r.lit + r.mem.size) || covered m x n rs

/-- What an access to `n` bytes adds to the price of the memory, at most. -/
def Space.rise (path : List Fact) (sp : Space) (x : MemPos) (n : Nat) : Nat :=
  if n = 0 ∨ covered sp.mem x n sp.high then 0 else memCost (peak path x.1 + x.2 + n) - memCost (foot path sp.end_.1 + sp.end_.2)

/-- Bytes of a copied buffer. -/
def Room.copied (path : List Fact) (r : Room) (g n : Nat) : Option Mem :=
  match r.off.count path with
  | some o => some [⟨.buf r.buf,o+g,n⟩]
  | none => if n = 32 ∧ peak path (some r.off) + g < modulus then
      some [⟨.word (.fetch r.buf (if g = 0 then r.off else .bin .add r.off (.lit g))),0,32⟩] else none

/-- What the parts say about `n` bytes that lie in one of them. -/
def findRoom (path : List Fact) (m : Mem) (x : MemPos) (n : Nat) : List Room → Option Mem
  | [] => if x.1 = none ∧ x.2 + n ≤ m.size then some (m.slice x.2 n) else none
  | r :: rs =>
    if x.1 = r.root ∧ r.lit ≤ x.2 ∧ x.2 - r.lit + n ≤ r.mem.size then some (r.mem.slice (x.2-r.lit) n) else
    let e := lastPos m rs
    if x.1 = e.1 ∧ e.2 ≤ x.2 ∧ x.2 - e.2 + n ≤ foot path (some r.len) then r.copied path (x.2-e.2) n else
    findRoom path m x n rs

/-- The buffer of which all bytes stand at a place, if `n` is its length. -/
def wholeRoom (m : Mem) (x : MemPos) (n : W) : List Room → Option Buf
  | [] => none
  | r :: rs => if n = .size r.buf ∧ r.len = n ∧ r.off = .lit 0 ∧ lastPos m rs = x then some r.buf else wholeRoom m x n rs

/-- The bytes at a place, and the memory after they were read. Reading behind the end makes the memory longer. -/
def Space.look (path : List Fact) (sp : Space) (x : MemPos) (n : Nat) : Option (Mem × Space) :=
  if n = 0 then some ([],sp) else
  match sp.high with
  | [] => if x.1 = none ∧ sp.loose = false then some (sp.mem.slice x.2 n,{sp with mem := sp.mem.extend x.2 n}) else
      (findRoom path sp.mem x n []).map (·,sp)
  | r :: rs =>
    if x.1 = r.root ∧ r.lit ≤ x.2 ∧ sp.loose = false then
      some (r.mem.slice (x.2-r.lit) n,{sp with high := {r with mem := r.mem.extend (x.2-r.lit) n} :: rs})
    else (findRoom path sp.mem x n (r :: rs)).map (·,sp)

/-- Everything before a place that lies in one of the parts, or behind the end if nothing is there. -/
def beforeRoom (x : MemPos) (loose : Bool) (m : Mem) : List Room → Option Space
  | [] => if x.1 = none ∧ (x.2 ≤ m.size ∨ loose = false) then some {mem := m.slice 0 x.2} else none
  | r :: rs =>
    if x.1 = r.root ∧ r.lit ≤ x.2 ∧ (x.2 - r.lit ≤ r.mem.size ∨ loose = false) then
      some {mem := m, high := {r with mem := r.mem.slice 0 (x.2-r.lit)} :: rs}
    else beforeRoom x true m rs

/-- How much of the newest part stands before a place with another root. -/
def Space.fore (path : List Fact) (x : MemPos) (root : Option W) (lit size : Nat) : Option Nat :=
  let (p,q) := headStart path root x.1
  if lit + q ≤ p + x.2 then some (min size (p+x.2-q-lit)) else none

/-- Everything before a place. The number says how many bytes may stand behind it, if that is known. -/
def Space.cut (path : List Fact) (sp : Space) (x : MemPos) : Option (Space × Option Nat) :=
  match beforeRoom x sp.loose sp.mem sp.high with
  | some t => some (t,if sp.loose = false ∧ sp.end_.1 = x.1 then some (sp.end_.2 - x.2) else none)
  | none =>
    match sp.high with
    | [] => (fore path x none 0 sp.mem.size).map fun k =>
      ({mem := sp.mem.take k, high := [{root := x.1, lit := x.2, clean := k = sp.mem.size && !sp.loose}]},
        if sp.loose then none else some (sp.mem.size-k))
    | r :: rs => (fore path x r.root r.lit r.mem.size).map fun k =>
      ({mem := sp.mem, high :=
          if r.mem.size = 0 then {r with root := x.1, lit := x.2, clean := r.clean && !sp.loose, mem := []} :: rs else
          {root := x.1, lit := x.2, clean := k = r.mem.size && !sp.loose} :: {r with mem := r.mem.take k} :: rs},
        if sp.loose then none else some (r.mem.size-k))

/-- Bytes at the end. -/
def Space.add (sp : Space) (d : Mem) (loose : Bool) : Space :=
  match sp.high with
  | [] => {mem := sp.mem ++ d, loose}
  | r :: rs => {mem := sp.mem, high := {r with mem := r.mem ++ d} :: rs, loose}

/-- Bytes within one of the parts. -/
def over_ (m : Mem) (x : MemPos) (d : Mem) : List Room → Option Space
  | [] => if x.1 = none ∧ x.2 + d.size ≤ m.size then some {mem := m.put x.2 d} else none
  | r :: rs =>
    if x.1 = r.root ∧ r.lit ≤ x.2 ∧ x.2 - r.lit + d.size ≤ r.mem.size then
      some {mem := m, high := {r with mem := r.mem.put (x.2-r.lit) d} :: rs}
    else (over_ m x d rs).map fun t => {t with high := r :: t.high}

/-- The memory after `d` was written. -/
def Space.write (path : List Fact) (sp : Space) (x : MemPos) (d : Mem) : Option Space :=
  if d.size = 0 then some sp else
  let other := match over_ sp.mem x d sp.high with
    | some t => some {t with loose := sp.loose}
    | none => (sp.cut path x).map fun (t,e) => t.add d !(e.any (· ≤ d.size))
  match sp.high with
  | [] => if x.1 = none ∧ sp.loose = false then some {sp with mem := sp.mem.put x.2 d} else other
  | _ => other

/-- The memory after `n` bytes of a buffer were copied. The number of bytes is not a literal and at least one. -/
def Space.pour (path : List Fact) (sp : Space) (x : MemPos) (b : Buf) (off n : W) : Option Space :=
  match sp.cut path x, n.seat path with
  | some (t,e), some y =>
    if 1 ≤ foot path (some n) ∧ peak path x.1 + peak path y.1 < modulus then
      some {t with
        high := {root := sumW x.1 y.1, lit := x.2+y.2, buf := b, off, len := n} :: t.high
        loose := !(e.any (· ≤ foot path (some n)))}
    else none
  | _, _ => none

/-! ### What they do -/

section Bytes_
omit H

theorem put_at {b d : Bytes} (pos : 0 < d.length) (k i : Nat) : (put b k d)[i]? =
    if i < k then some (b[i]?.getD 0) else if i < k + d.length then d[i-k]? else b[i]? := by
  have ne : d.isEmpty = false := by cases d <;> simp_all
  unfold put
  rw [ne]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [List.append_assoc,List.getElem?_append,slice_length,slice_get]
  by_cases lt : i < k
  · rw [ite_eq_left lt,ite_eq_left lt,ite_eq_left lt,Nat.zero_add]
  rw [ite_eq_right lt,ite_eq_right lt,List.getElem?_append]
  by_cases in_ : i < k + d.length
  · rw [ite_eq_left in_,ite_eq_left (by omega)]
  · rw [ite_eq_right in_,ite_eq_right (by omega),List.getElem?_drop]
    congr 1; omega

theorem put_eq {b d : Bytes} (pos : 0 < d.length) (k : Nat) :
    put b k d = slice b 0 k ++ d ++ b.drop (k+d.length) := by
  have ne : d.isEmpty = false := by cases d <;> simp_all
  unfold put
  rw [ne]; rfl

theorem extend_eq {b : Bytes} {k n : Nat} (pos : n ≠ 0) :
    Storage.extend b k n = b ++ List.replicate (k+n-b.length) 0 := by
  unfold Storage.extend
  split
  · next h => rw [show k+n-b.length = 0 by omega]; simp
  · rfl

theorem BytesAt.lt {b xs : Bytes} {k i : Nat} (h : BytesAt b k xs) (lt : i < xs.length) : k+i < b.length := by
  have := h i lt
  rw [List.getElem?_eq_getElem lt] at this
  exact (List.getElem?_eq_some_iff.mp this).1

theorem BytesAt.append {b xs : Bytes} {k : Nat} (h : BytesAt b k xs) (c : Bytes) : BytesAt (b ++ c) k xs := fun i lt => by
  rw [List.getElem?_append_left (h.lt lt)]; exact h i lt

/-- A part of what is known. Behind the end of the memory everything reads as zero. -/
theorem BytesAt.part {b xs : Bytes} {k : Nat} (h : BytesAt b k xs) {o n : Nat}
    (fits : o + n ≤ xs.length ∨ b.length = k + xs.length) : slice b (k+o) n = slice xs o n := by
  refine slice_ext (slice_length _ _ _) (slice_length _ _ _) fun i lt => ?_
  rw [slice_get,slice_get,ite_eq_left lt,ite_eq_left lt]
  by_cases in_ : o + i < xs.length
  · rw [← h _ in_,Nat.add_assoc]
  · rw [List.getElem?_eq_none (l := b) (by omega),List.getElem?_eq_none (l := xs) (by omega)]

theorem BytesAt.front {b xs : Bytes} {k : Nat} (h : BytesAt b k xs) {y : Nat} (le : k + xs.length ≤ y) :
    BytesAt (slice b 0 y) k xs := fun i lt => by
  rw [slice_get,ite_eq_left (by omega),Nat.zero_add,h i lt,List.getElem?_eq_getElem lt]; rfl

theorem BytesAt.cut {b xs : Bytes} {k n : Nat} (h : BytesAt b k xs) (fits : n ≤ xs.length ∨ b.length = k + xs.length) :
    BytesAt (slice b 0 (k+n)) k (slice xs 0 n) := fun i lt => by
  rw [slice_length] at lt
  rw [slice_get,slice_get,ite_eq_left (by omega),ite_eq_left lt,Nat.zero_add,Nat.zero_add]
  by_cases in_ : i < xs.length
  · rw [h i in_]
  · rw [List.getElem?_eq_none (l := b) (by omega),List.getElem?_eq_none (l := xs) (by omega)]

theorem BytesAt.apart {b xs d : Bytes} {k x : Nat} (h : BytesAt b k xs) (pos : 0 < d.length)
    (away : k + xs.length ≤ x ∨ x + d.length ≤ k) : BytesAt (put b x d) k xs := fun i lt => by
  rw [put_at pos]
  rcases away with le | le
  · rw [ite_eq_left (by omega),h i lt,List.getElem?_eq_getElem lt]; rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; exact h i lt

/-- A write within a part, or at the end of the memory. -/
theorem BytesAt.put {b xs d : Bytes} {k o : Nat} (h : BytesAt b k xs) (pos : 0 < d.length)
    (fits : o + d.length ≤ xs.length ∨ b.length = k + xs.length) : BytesAt (put b (k+o) d) k (EVM.put xs o d) := fun i lt => by
  have len : (EVM.put xs o d).length = max (o+d.length) xs.length := by
    rw [put_eq pos]
    simp only [List.length_append,slice_length,List.length_drop]; omega
  rw [len] at lt
  rw [put_at pos,put_at pos]
  by_cases a : i < o
  · rw [ite_eq_left (by omega),ite_eq_left a]
    by_cases in_ : i < xs.length
    · rw [h i in_]
    · rw [List.getElem?_eq_none (l := b) (by omega),List.getElem?_eq_none (l := xs) (by omega)]
  rw [ite_eq_right (by omega),ite_eq_right a]
  by_cases c : i < o + d.length
  · rw [ite_eq_left (by omega),ite_eq_left c]; congr 1; omega
  · rw [ite_eq_right (by omega),ite_eq_right c]
    exact h i (by omega)

theorem BytesAt.none (b : Bytes) (k : Nat) : BytesAt b k [] := fun _ lt => absurd lt (Nat.not_lt_zero _)

theorem BytesAt.grow {b xs d : Bytes} {k : Nat} (h : BytesAt b k xs) (len : b.length = k + xs.length) :
    BytesAt (b ++ d) k (xs ++ d) := fun i lt => by
  by_cases in_ : i < xs.length
  · rw [List.getElem?_append_left (h.lt in_),List.getElem?_append_left in_]; exact h i in_
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]; congr 1; omega

end Bytes_

theorem Mem.size_den (ρ : Val) (m : Mem) : m.size = (m.den ρ).length := (Mem.den_length ρ m).symm

theorem Mem.put_size [Hash] (ρ : Val) (m : Mem) (o : Nat) (d : Mem) (pos : 0 < d.size) :
    (m.put o d).size = max (o+d.size) m.size := by
  rw [Mem.size_den ρ,Mem.put_den,put_eq (by rw [Mem.den_length]; exact pos)]
  simp only [List.length_append,slice_length,List.length_drop,Mem.den_length]; omega

theorem Mem.slice_size [Hash] (ρ : Val) (m : Mem) (o n : Nat) : (m.slice o n).size = n := by
  rw [Mem.size_den ρ,Mem.slice_den,slice_length]

theorem Mem.take_size [Hash] (ρ : Val) (m : Mem) (n : Nat) : (m.take n).size = min n m.size := by
  rw [Mem.size_den ρ,Mem.take_den,List.length_take,Mem.den_length]

theorem Rooms.append {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) (c : Bytes) : Rooms ρ m (b ++ c) hs := by
  induction hs with
  | nil => exact BytesAt.append h c
  | cons r rs ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    refine ⟨ih h1,h2,h3.append c,fun cl i lo hi => ?_,h5.append c⟩
    have := h4 cl i lo hi
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this

theorem Rooms.front {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) {y : Nat}
    (le : placeDen ρ (lastPos m hs) ≤ y) : Rooms ρ m (slice b 0 y) hs := by
  induction hs with
  | nil =>
    refine BytesAt.front h ?_
    rw [Mem.den_length]; exact le
  | cons r rs ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    have le' : placeDen ρ (r.root,r.lit) + r.mem.size ≤ y := by
      unfold placeDen at le ⊢; simp only [lastPos] at le; dsimp only; omega
    refine ⟨ih h1 (by omega),h2,h3.front (by rw [slice_length]; omega),fun cl i lo hi => ?_,h5.front (by rw [Mem.den_length]; exact le')⟩
    rw [slice_get,ite_eq_left (by omega),Nat.zero_add,h4 cl i lo hi]; rfl

theorem ending_le {m : Mem} {b : Bytes} {r : Room} {rs : List Room} (h : Rooms ρ m b (r :: rs)) :
    placeDen ρ (lastPos m rs) + r.len.den ρ + r.mem.size ≤ placeDen ρ (lastPos m (r :: rs)) := by
  have := h.2.1
  unfold placeDen at this ⊢
  simp only [lastPos] at this ⊢; omega

theorem Room.copied_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {r : Room} {g n : Nat} {d : Mem}
    (h : r.copied path g n = some d) : d.den ρ = slice (ρ.buf r.buf) (r.off.den ρ + g) n := by
  unfold Room.copied at h
  split at h
  · next o e =>
    cases h
    have : r.off.den ρ = o := W.count_den wf holds e
    rw [this]
    simp [Mem.den,Chunk.den,Src.den]
  · split at h <;> cases h
    next c =>
    obtain ⟨rfl,small⟩ := c
    rw [Mem.toWord_den wf (w := .fetch r.buf _) rfl,W.den,← read_slice,write_read _ _ (slice_length _ _ _)]
    congr 1
    split
    · next z => rw [z]; rfl
    · have := peak_le wf holds (some r.off)
      simp only [rootDen] at this
      simp only [W.den,Bin.eval]
      rw [Nat.mod_eq_of_lt (a := g) (by omega),Nat.mod_eq_of_lt (by omega)]

theorem find_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs)
    {x : MemPos} {n : Nat} {d : Mem} (e : findRoom path m x n hs = some d) :
    d.den ρ = slice b (placeDen ρ x) n ∧ placeDen ρ x + n ≤ placeDen ρ (lastPos m hs) := by
  induction hs with
  | nil =>
    unfold findRoom at e
    split at e <;> cases e
    next c =>
    have here : placeDen ρ x = 0 + x.2 := by unfold placeDen; rw [c.1]; rfl
    rw [here,Mem.slice_den]
    refine ⟨(BytesAt.part h (.inl (by rw [Mem.den_length]; exact c.2))).symm,?_⟩
    change 0 + x.2 + n ≤ 0 + m.size; omega
  | cons r rs ih =>
    have all := ending_le h
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    unfold findRoom at e
    split at e
    · next c =>
      cases e
      have here : placeDen ρ x = placeDen ρ (r.root,r.lit) + (x.2-r.lit) := by
        unfold placeDen; rw [c.1]; dsimp only; omega
      rw [here,Mem.slice_den]
      refine ⟨(h5.part (.inl (by rw [Mem.den_length]; exact c.2.2))).symm,?_⟩
      unfold placeDen; simp only [lastPos]; omega
    dsimp only at e
    split at e
    · next c =>
      have here : placeDen ρ x = placeDen ρ (lastPos m rs) + (x.2-(lastPos m rs).2) := by
        unfold placeDen; rw [c.1]; omega
      have len := foot_le wf holds (some r.len)
      simp only [rootDen] at len
      rw [Room.copied_den wf holds e,here,h3.part (.inl (by rw [slice_length]; omega))]
      refine ⟨?_,by omega⟩
      refine slice_ext (slice_length _ _ _) (slice_length _ _ _) fun i lt => ?_
      rw [slice_get,slice_get,slice_get,ite_eq_left lt,ite_eq_left lt,ite_eq_left (by omega),Nat.add_assoc]; rfl
    · have := ih h1 e
      exact ⟨this.1,by omega⟩

/-- Reading. -/
theorem Space.look_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {sp t : Space} {b : Bytes} (h : sp.Is ρ b)
    {x : MemPos} {n : Nat} {d : Mem} (e : sp.look path x n = some (d,t)) :
    d.den ρ = slice b (placeDen ρ x) n ∧ t.Is ρ (Storage.extend b (placeDen ρ x) n) := by
  have inside {hs : List Room} (same : hs = sp.high) {d : Mem} (e : findRoom path sp.mem x n hs = some d) :
      d.den ρ = slice b (placeDen ρ x) n ∧ sp.Is ρ (Storage.extend b (placeDen ρ x) n) := by
    subst same
    have ⟨a,le⟩ := find_den wf holds h.rooms e
    refine ⟨a,?_⟩
    unfold Storage.extend
    rw [ite_eq_left (.inr (Nat.le_trans le h.size))]; exact h
  unfold Space.look at e
  split at e
  · next z =>
    cases e; subst z
    refine ⟨by simp [Mem.den,slice],?_⟩
    unfold Storage.extend; rw [ite_eq_left (.inl rfl)]; exact h
  next pos =>
  split at e
  · next hs =>
    split at e
    · next c =>
      cases e
      obtain ⟨m,high,loose⟩ := sp
      dsimp only at hs c ⊢
      obtain ⟨root,rfl⟩ := c
      subst hs
      have flat : b = m.den ρ := Lay.flat h
      have here : placeDen ρ x = x.2 := by unfold placeDen; rw [root]; exact Nat.zero_add _
      rw [here,Mem.slice_den,← flat]
      refine ⟨rfl,Lay.of ?_⟩
      dsimp only; rw [Mem.extend_den,← flat]
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
      obtain ⟨d',e,rfl,rfl⟩ := e
      exact inside hs.symm e
  · next r rs hs =>
    split at e
    · next c =>
      cases e
      obtain ⟨m,high,loose⟩ := sp
      dsimp only at hs c ⊢
      obtain ⟨root,le,rfl⟩ := c
      subst hs
      have len := h.whole rfl
      obtain ⟨h1,h2,h3,h4,h5⟩ := h.rooms
      have here : placeDen ρ x = placeDen ρ (r.root,r.lit) + (x.2-r.lit) := by
        unfold placeDen; rw [root]; dsimp only; omega
      have len' : b.length = placeDen ρ (r.root,r.lit) + (r.mem.den ρ).length := by
        rw [len,Mem.den_length]; unfold placeDen; simp only [lastPos]; omega
      rw [here,Mem.slice_den,h5.part (.inr len'),extend_eq pos]
      have old := h.rooms.append (List.replicate (placeDen ρ (r.root,r.lit) + (x.2-r.lit) + n - b.length) 0)
      refine ⟨rfl,⟨⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,?_⟩,?_,?_⟩⟩
      · dsimp only
        rw [Mem.extend_den,extend_eq pos]
        have := h5.grow (d := List.replicate (placeDen ρ (r.root,r.lit) + (x.2-r.lit) + n - b.length) 0) len'
        rw [show x.2 - r.lit + n - (r.mem.den ρ).length = placeDen ρ (r.root,r.lit) + (x.2-r.lit) + n - b.length by omega]
        exact this
      all_goals
        have size : (r.mem.extend (x.2-r.lit) n).size = r.mem.size + (placeDen ρ (r.root,r.lit) + (x.2-r.lit) + n - b.length) := by
          rw [Mem.size_den ρ,Mem.extend_den,extend_eq pos,List.length_append,List.length_replicate,Mem.den_length]
          rw [Mem.den_length] at len'; omega
        unfold placeDen at size len' ⊢
        rw [Mem.den_length] at len'
        simp only [lastPos,List.length_append,List.length_replicate] at size len' ⊢
      · omega
      · intro _; omega
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
      obtain ⟨d',e,rfl,rfl⟩ := e
      exact inside hs.symm e

theorem ending_top (ρ : Val) (m : Mem) (r : Room) (rs : List Room) :
    placeDen ρ (lastPos m (r :: rs)) = placeDen ρ (r.root,r.lit) + r.mem.size := by
  unfold placeDen; simp only [lastPos]; omega

/-- What `cut` gives. -/
structure Cuts (ρ : Val) (t : Space) (b : Bytes) (x : Nat) : Prop where
  rooms : Rooms ρ t.mem (slice b 0 x) t.high
  ends : placeDen ρ t.end_ = x

theorem before_den {m : Mem} {b : Bytes} {hs : List Room} {loose : Bool} (h : Rooms ρ m b hs)
    (whole : loose = false → b.length = placeDen ρ (lastPos m hs)) {x : MemPos} {t : Space}
    (e : beforeRoom x loose m hs = some t) : Cuts ρ t b (placeDen ρ x) := by
  induction hs generalizing loose with
  | nil =>
    unfold beforeRoom at e
    split at e <;> cases e
    next c =>
    have here : placeDen ρ x = 0 + x.2 := by unfold placeDen; rw [c.1]; rfl
    rw [here]
    refine ⟨?_,?_⟩
    · change BytesAt _ 0 (Mem.den ρ (m.slice 0 x.2))
      rw [Mem.slice_den]
      refine BytesAt.cut h (c.2.imp (fun le => by rw [Mem.den_length]; exact le) fun l => ?_)
      rw [whole l,Mem.den_length]; rfl
    · change 0 + (m.slice 0 x.2).size = _
      rw [Mem.slice_size ρ]
  | cons r rs ih =>
    have all := ending_le h
    have h' := h
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    unfold beforeRoom at e
    split at e
    · next c =>
      cases e
      have here : placeDen ρ x = placeDen ρ (r.root,r.lit) + (x.2-r.lit) := by
        unfold placeDen; rw [c.1]; dsimp only; omega
      rw [here]
      refine ⟨⟨h1.front (by omega),h2,h3.front (by rw [slice_length]; omega),fun cl i lo hi => ?_,?_⟩,?_⟩
      · rw [slice_get,ite_eq_left (by dsimp only at hi; omega),Nat.zero_add,h4 cl i lo hi]; rfl
      · change BytesAt _ _ (Mem.den ρ (r.mem.slice 0 (x.2-r.lit)))
        rw [Mem.slice_den]
        refine h5.cut (c.2.2.imp (fun le => by rw [Mem.den_length]; exact le) fun l => ?_)
        rw [whole l,Mem.den_length,ending_top]
      · change placeDen ρ (lastPos m ({r with mem := _} :: rs)) = _
        rw [ending_top,Mem.slice_size ρ]
    · exact ih (loose := true) h1 (fun h => nomatch h) e

theorem fore_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {x : MemPos} {root : Option W} {lit size k : Nat}
    (e : Space.fore path x root lit size = some k) : k ≤ size ∧ placeDen ρ (root,lit) + k ≤ placeDen ρ x := by
  unfold Space.fore at e
  dsimp only at e
  split at e <;> cases e
  have := headStart_le wf holds root x.1
  unfold placeDen
  exact ⟨Nat.min_le_left _ _,by dsimp only; omega⟩

theorem Space.cut_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {sp t : Space} {b : Bytes} (h : sp.Is ρ b)
    {x : MemPos} {k : Option Nat} (e : sp.cut path x = some (t,k)) :
    Cuts ρ t b (placeDen ρ x) ∧ ∀ n, k = some n → b.length ≤ placeDen ρ x + n := by
  unfold Space.cut at e
  split at e
  · next t' e' =>
    cases e
    refine ⟨before_den h.rooms h.whole e',fun n c => ?_⟩
    split at c <;> cases c
    next c =>
    rw [h.whole c.1]
    have := c.2
    unfold Space.end_ at this ⊢
    unfold placeDen; rw [this]; omega
  obtain ⟨m,high,loose⟩ := sp
  have rooms := h.rooms
  have whole := h.whole
  dsimp only at e rooms whole
  split at e
  · simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨n,e,rfl,rfl⟩ := e
    obtain ⟨le,front⟩ := fore_le wf holds e
    have base : placeDen ρ (none,0) + n = n := by unfold placeDen; simp [rootDen]
    rw [base] at front
    have flat : placeDen ρ (lastPos (m.take n) []) = n := by
      change 0 + (m.take n).size = n
      rw [Mem.take_size ρ]; omega
    have known : BytesAt (slice b 0 (placeDen ρ x)) 0 (Mem.den ρ (m.take n)) := by
      rw [Mem.take_den]
      intro i lt
      rw [List.length_take,Mem.den_length] at lt
      rw [slice_get,ite_eq_left (by omega),Nat.zero_add,List.getElem?_take,ite_eq_left (by omega)]
      have : i < (m.den ρ).length := by rw [Mem.den_length]; omega
      have got := rooms i this
      rw [Nat.zero_add] at got
      rw [Nat.zero_add,got,List.getElem?_eq_getElem this]; rfl
    refine ⟨⟨⟨known,?_,?_,fun cl i lo hi => ?_,BytesAt.none _ _⟩,?_⟩,fun k c => ?_⟩
    · rw [flat]
      change n + 0 ≤ rootDen ρ x.1 + x.2
      unfold placeDen at front; omega
    · change BytesAt _ _ (slice _ _ 0); exact BytesAt.none _ _
    · rw [flat] at lo
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cl
      have len := whole cl.2
      have top : placeDen ρ (lastPos m []) = m.size := by change 0 + m.size = _; omega
      change n + 0 ≤ i at lo
      rw [slice_get,ite_eq_left (by change i < placeDen ρ (x.1,x.2); exact hi),List.getElem?_eq_none (by omega)]; rfl
    · change placeDen ρ (lastPos _ (_ :: _)) = _
      rw [ending_top]; exact Nat.add_zero _
    · split at c <;> cases c
      next l =>
      have len := whole (Bool.eq_false_iff.mpr l)
      have top : placeDen ρ (lastPos m []) = m.size := by change 0 + m.size = _; omega
      omega
  · next r rs _ =>
    simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
    obtain ⟨n,e,rfl,rfl⟩ := e
    obtain ⟨le,front⟩ := fore_le wf holds e
    have all := ending_le rooms
    have top := ending_top ρ m r rs
    rw [top] at whole all
    obtain ⟨h1,h2,h3,h4,h5⟩ := rooms
    refine ⟨?_,fun k c => ?_⟩
    · split
      · next none_ =>
        refine ⟨⟨h1.front (by omega),?_,h3.front (by rw [slice_length]; omega),fun cl i lo hi => ?_,BytesAt.none _ _⟩,?_⟩
        · change placeDen ρ (lastPos m rs) + r.len.den ρ ≤ placeDen ρ x; omega
        · simp only [Bool.and_eq_true,Bool.not_eq_true'] at cl
          rw [slice_get,ite_eq_left (by change i < placeDen ρ (x.1,x.2); exact hi),Nat.zero_add]
          by_cases in_ : i < placeDen ρ (r.root,r.lit)
          · rw [h4 cl.1 i lo in_]; rfl
          · rw [List.getElem?_eq_none (by rw [whole cl.2]; omega)]; rfl
        · change placeDen ρ (lastPos _ (_ :: _)) = _
          rw [ending_top]; exact Nat.add_zero _
      · have part : Rooms ρ m (slice b 0 (placeDen ρ x)) ({r with mem := r.mem.take n} :: rs) := by
          refine ⟨h1.front (by omega),h2,h3.front (by rw [slice_length]; omega),fun cl i lo hi => ?_,?_⟩
          · rw [slice_get,ite_eq_left (by dsimp only at hi; omega),Nat.zero_add,h4 cl i lo hi]; rfl
          · change BytesAt _ _ (Mem.den ρ (r.mem.take n))
            rw [Mem.take_den]
            intro i lt
            rw [List.length_take,Mem.den_length] at lt
            have : i < (r.mem.den ρ).length := by rw [Mem.den_length]; omega
            rw [slice_get,ite_eq_left (by dsimp only; omega),List.getElem?_take,ite_eq_left (by omega),Nat.zero_add,h5 i this,
              List.getElem?_eq_getElem this]; rfl
        have last : placeDen ρ (lastPos m ({r with mem := r.mem.take n} :: rs)) = placeDen ρ (r.root,r.lit) + n := by
          rw [ending_top,Mem.take_size ρ]; dsimp only; omega
        refine ⟨⟨part,?_,?_,fun cl i lo hi => ?_,BytesAt.none _ _⟩,?_⟩
        · dsimp only; rw [last]; change _ + 0 ≤ placeDen ρ x; omega
        · change BytesAt _ _ (slice _ _ 0); exact BytesAt.none _ _
        · dsimp only at lo; rw [last] at lo
          simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cl
          change _ + 0 ≤ i at lo
          rw [slice_get,ite_eq_left (by change i < placeDen ρ (x.1,x.2); exact hi),
            List.getElem?_eq_none (by rw [whole cl.2]; omega)]; rfl
        · change placeDen ρ (lastPos _ (_ :: _)) = _
          rw [ending_top]; exact Nat.add_zero _
    · split at c <;> cases c
      next l =>
      rw [whole (Bool.eq_false_iff.mpr l)]; omega

theorem Space.add_den {t : Space} {b c : Bytes} {x : Nat} (h : Cuts ρ t b x) (d : Mem) {loose : Bool}
    (whole : loose = false → c = []) : (t.add d loose).Is ρ (slice b 0 x ++ d.den ρ ++ c) := by
  obtain ⟨rooms,ends⟩ := h
  obtain ⟨m,high,l⟩ := t
  have more := rooms.append (d.den ρ ++ c)
  rw [← List.append_assoc] at more
  have size : ((m ++ d) : Mem).size = m.size + d.size := by simp [Mem.size]
  cases high with
  | nil =>
    have len : (m.den ρ).length = x := by rw [Mem.den_length,← ends]; exact (Nat.zero_add _).symm
    have known : BytesAt (slice b 0 x ++ d.den ρ) 0 ((m ++ d : Mem).den ρ) := by
      rw [Mem.append_den]
      exact BytesAt.grow rooms (by rw [slice_length,len,Nat.zero_add])
    have ends' : placeDen ρ (lastPos (m ++ d) []) = x + d.size := by
      change 0 + (m ++ d : Mem).size = _
      rw [size,← ends]; change _ = 0 + m.size + _; omega
    refine ⟨BytesAt.append known c,?_,fun e => ?_⟩
    · change placeDen ρ (lastPos (m ++ d) []) ≤ _
      rw [ends']; simp only [List.length_append,slice_length,Mem.den_length]; omega
    · change _ = placeDen ρ (lastPos (m ++ d) [])
      rw [ends',whole e]; simp only [List.length_append,slice_length,Mem.den_length,List.length_nil]; omega
  | cons r rs =>
    change placeDen ρ (lastPos m (r :: rs)) = x at ends
    rw [ending_top] at ends
    have size : ((r.mem ++ d) : Mem).size = r.mem.size + d.size := by simp [Mem.size]
    have ends' : placeDen ρ (lastPos m ({r with mem := r.mem ++ d} :: rs)) = x + d.size := by
      rw [ending_top,size]; dsimp only; omega
    refine ⟨⟨more.1,more.2.1,more.2.2.1,more.2.2.2.1,?_⟩,?_,fun e => ?_⟩
    · change BytesAt _ _ (Mem.den ρ (r.mem ++ d))
      rw [Mem.append_den]
      exact (rooms.2.2.2.2.grow (by rw [slice_length,Mem.den_length]; exact ends.symm)).append c
    · change placeDen ρ (lastPos m ({r with mem := r.mem ++ d} :: rs)) ≤ _
      rw [ends']; simp only [List.length_append,slice_length,Mem.den_length]; omega
    · change _ = placeDen ρ (lastPos m ({r with mem := r.mem ++ d} :: rs))
      rw [ends',whole e]; simp only [List.length_append,slice_length,Mem.den_length,List.length_nil]; omega

theorem over_den {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) {x : MemPos} {d : Mem} (pos : 0 < d.size)
    {t : Space} (e : over_ m x d hs = some t) : Rooms ρ t.mem (put b (placeDen ρ x) (d.den ρ)) t.high ∧
      t.end_ = lastPos m hs ∧ placeDen ρ x + d.size ≤ placeDen ρ (lastPos m hs) ∧ t.mem.size = m.size := by
  have pos' : 0 < (d.den ρ).length := by rw [Mem.den_length]; exact pos
  induction hs generalizing t with
  | nil =>
    unfold over_ at e
    split at e <;> cases e
    next c =>
    have here : placeDen ρ x = 0 + x.2 := by unfold placeDen; rw [c.1]; rfl
    have size : (m.put x.2 d).size = m.size := by rw [Mem.put_size ρ _ _ _ pos]; omega
    rw [here]
    refine ⟨?_,?_,?_,size⟩
    · change BytesAt _ 0 (Mem.den ρ (m.put x.2 d))
      rw [Mem.put_den]
      exact BytesAt.put h pos' (.inl (by rw [Mem.den_length,Mem.den_length]; exact c.2))
    · change (none,(m.put x.2 d).size) = (none,m.size); rw [size]
    · change 0 + x.2 + d.size ≤ 0 + m.size; omega
  | cons r rs ih =>
    have all := ending_le h
    have top := ending_top ρ m r rs
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    unfold over_ at e
    split at e
    · next c =>
      cases e
      have here : placeDen ρ x = placeDen ρ (r.root,r.lit) + (x.2-r.lit) := by
        unfold placeDen; rw [c.1]; dsimp only; omega
      have size : (r.mem.put (x.2-r.lit) d).size = r.mem.size := by rw [Mem.put_size ρ _ _ _ pos]; omega
      have low {hs : List Room} (h : Rooms ρ m b hs) (le : placeDen ρ (lastPos m hs) ≤ placeDen ρ x) :
          Rooms ρ m (put b (placeDen ρ x) (d.den ρ)) hs := by
        induction hs with
        | nil => exact BytesAt.apart h pos' (.inl (by rw [Mem.den_length]; exact le))
        | cons r rs ih =>
          rw [ending_top] at le
          obtain ⟨h1,h2,h3,h4,h5⟩ := h
          refine ⟨ih h1 (by omega),h2,h3.apart pos' (.inl (by rw [slice_length]; omega)),fun cl i lo hi => ?_,
            h5.apart pos' (.inl (by rw [Mem.den_length]; exact le))⟩
          rw [put_at pos',ite_eq_left (by omega),h4 cl i lo hi]; rfl
      refine ⟨⟨low h1 (by omega),h2,h3.apart pos' (.inl (by rw [slice_length]; omega)),fun cl i lo hi => ?_,?_⟩,?_,by omega,rfl⟩
      · rw [put_at pos',ite_eq_left (by dsimp only at hi; omega),h4 cl i lo hi]; rfl
      · change BytesAt _ _ (Mem.den ρ (r.mem.put _ d))
        rw [Mem.put_den,here]
        exact h5.put pos' (.inl (by rw [Mem.den_length,Mem.den_length]; exact c.2.2))
      · change (r.root,r.lit+(r.mem.put (x.2-r.lit) d).size) = (r.root,r.lit+r.mem.size); rw [size]
    · simp only [Option.map_eq_some_iff] at e
      obtain ⟨t',e,rfl⟩ := e
      obtain ⟨a,b_,c,d_⟩ := ih h1 e
      change lastPos t'.mem t'.high = _ at b_
      refine ⟨⟨a,?_,?_,?_,?_⟩,rfl,by omega,d_⟩
      · dsimp only; rw [b_]; exact h2
      · dsimp only; rw [b_]
        exact h3.apart pos' (.inr (by rw [Mem.den_length]; omega))
      · dsimp only; rw [b_]
        intro cl i lo hi
        rw [put_at pos',ite_eq_right (by omega),ite_eq_right (by rw [Mem.den_length]; omega)]; exact h4 cl i lo hi
      · exact h5.apart pos' (.inr (by rw [Mem.den_length]; omega))

/-- Writing. -/
theorem Space.write_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {sp t : Space} {b : Bytes} (h : sp.Is ρ b)
    {x : MemPos} {d : Mem} (e : sp.write path x d = some t) : t.Is ρ (put b (placeDen ρ x) (d.den ρ)) := by
  unfold Space.write at e
  split at e
  · next z =>
    cases e
    have : d.den ρ = [] := List.eq_nil_of_length_eq_zero (by rw [Mem.den_length]; exact z)
    rw [this]; exact h
  next nz =>
  have pos : 0 < d.size := Nat.pos_of_ne_zero nz
  have pos' : 0 < (d.den ρ).length := by rw [Mem.den_length]; exact pos
  have other {t : Space} (e : (match over_ sp.mem x d sp.high with
      | some t => some {t with loose := sp.loose}
      | none => (sp.cut path x).map fun (t,e) => t.add d !(e.any (· ≤ d.size))) = some t) :
      t.Is ρ (put b (placeDen ρ x) (d.den ρ)) := by
    split at e
    · next t' e' =>
      cases e
      obtain ⟨a,b_,c,_⟩ := over_den h.rooms pos e'
      have size := h.size
      have len : (put b (placeDen ρ x) (d.den ρ)).length = b.length := by
        rw [put_eq pos']
        simp only [List.length_append,slice_length,List.length_drop,Mem.den_length]; omega
      refine ⟨a,?_,fun l => ?_⟩
      · change placeDen ρ t'.end_ ≤ _; rw [b_,len]; exact size
      · change _ = placeDen ρ t'.end_; rw [b_,len]; exact h.whole l
    · simp only [Option.map_eq_some_iff] at e
      obtain ⟨⟨t',k⟩,e,rfl⟩ := e
      obtain ⟨cut,more⟩ := Space.cut_den wf holds h e
      rw [put_eq pos']
      refine Space.add_den cut d fun l => ?_
      simp only [Bool.not_eq_false',Option.any_eq_true,decide_eq_true_eq] at l
      obtain ⟨n,rfl,le⟩ := l
      have := more n rfl
      exact List.drop_eq_nil_of_le (by rw [Mem.den_length]; omega)
  dsimp only at e
  split at e
  · next hs =>
    split at e
    · next c =>
      cases e
      obtain ⟨m,high,loose⟩ := sp
      dsimp only at hs c ⊢
      obtain ⟨root,rfl⟩ := c
      subst hs
      have flat : b = m.den ρ := Lay.flat h
      have here : placeDen ρ x = x.2 := by unfold placeDen; rw [root]; exact Nat.zero_add _
      rw [here]
      refine Lay.of ?_
      dsimp only; rw [Mem.put_den,← flat]
    · exact other e
  · exact other e

/-- Copying. -/
theorem Space.pour_den (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {sp t : Space} {b : Bytes} (h : sp.Is ρ b)
    {x : MemPos} {f : Buf} {off n : W} (e : sp.pour path x f off n = some t) :
    t.Is ρ (put b (placeDen ρ x) (slice (ρ.buf f) (off.den ρ) (n.den ρ))) := by
  unfold Space.pour at e
  split at e <;> try contradiction
  next t' k y cut seat =>
  split at e <;> cases e
  next c =>
  have len := W.seat_den wf holds seat
  have low := foot_le wf holds (some n)
  simp only [rootDen] at low
  have pos : 0 < (slice (ρ.buf f) (off.den ρ) (n.den ρ)).length := by rw [slice_length]; omega
  obtain ⟨⟨rooms,ends⟩,more⟩ := Space.cut_den wf holds h cut
  change placeDen ρ (lastPos t'.mem t'.high) = _ at ends
  have there : placeDen ρ (sumW x.1 y.1,x.2+y.2) = placeDen ρ x + n.den ρ := by
    have := peak_le wf holds x.1
    have := peak_le wf holds y.1
    rw [len]
    unfold placeDen
    rw [sumW_den ρ _ _ wf,Nat.mod_eq_of_lt (by omega)]; dsimp only; omega
  have old := rooms.append (slice (ρ.buf f) (off.den ρ) (n.den ρ) ++ b.drop (placeDen ρ x + (slice (ρ.buf f) (off.den ρ) (n.den ρ)).length))
  rw [← List.append_assoc] at old
  rw [put_eq pos]
  have last : placeDen ρ (lastPos t'.mem ({root := sumW x.1 y.1, lit := x.2+y.2, buf := f, off, len := n} :: t'.high)) =
      placeDen ρ x + n.den ρ := by rw [ending_top]; exact there
  refine ⟨⟨old,?_,?_,fun _ i lo hi => ?_,BytesAt.none _ _⟩,?_,fun l => ?_⟩
  · dsimp only; rw [there,ends]; exact Nat.le_refl _
  · dsimp only; rw [ends]
    refine BytesAt.append (fun i lt => ?_) _
    rw [List.getElem?_append_right (by rw [slice_length]; omega),slice_length,Nat.add_sub_cancel_left]
  · dsimp only at lo hi; rw [there] at hi; omega
  · dsimp only; rw [last]; simp only [List.length_append,slice_length]; omega
  · dsimp only at l ⊢; rw [last]
    simp only [Bool.not_eq_false',Option.any_eq_true,decide_eq_true_eq] at l
    obtain ⟨m,rfl,le⟩ := l
    have := more m rfl
    simp only [List.length_append,slice_length,List.length_drop]; omega

/-! ### Prices -/

omit H in
theorem words_le {a b : Nat} (h : a ≤ b) : words a ≤ words b := by unfold words; omega

omit H in
theorem memCost_mono {a b : Nat} (h : a ≤ b) : memCost a ≤ memCost b := by
  unfold memCost
  have w := words_le h
  have := Nat.div_le_div_right (c := 512) (Nat.pow_le_pow_left w 2)
  omega

theorem covered_le {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) {x : MemPos} {n : Nat}
    (e : covered m x n hs = true) : placeDen ρ x + n ≤ placeDen ρ (lastPos m hs) := by
  induction hs with
  | nil =>
    simp only [covered,decide_eq_true_eq] at e
    unfold placeDen; rw [e.1]; simp only [lastPos]; omega
  | cons r rs ih =>
    simp only [covered,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with e | e
    · unfold placeDen; rw [e.1]; simp only [lastPos]; omega
    · have := ending_le h; have := ih h.1 e; omega

theorem Space.rise_le (wf : ρ.WF) (holds : ∀ f ∈ path, f.holds ρ) {sp : Space} {b : Bytes} (h : sp.Is ρ b)
    (x : MemPos) {n k : Nat} (le : n ≤ k) : expand b (placeDen ρ x) n ≤ sp.rise path x k := by
  unfold expand Space.rise
  split
  · exact Nat.zero_le _
  split
  · next none_ some_ =>
    have inside := covered_le h.rooms (some_.resolve_left (by omega))
    have := memCost_mono (show placeDen ρ x + n ≤ b.length from Nat.le_trans (by omega) h.size)
    omega
  have a := peak_le wf holds x.1
  have b_ := foot_le wf holds sp.end_.1
  have size := h.size
  change placeDen ρ sp.end_ ≤ _ at size
  unfold placeDen at size ⊢
  have := memCost_mono (show rootDen ρ x.1 + x.2 + n ≤ peak path x.1 + x.2 + k by omega)
  have := memCost_mono (show foot path sp.end_.1 + sp.end_.2 ≤ b.length by omega)
  omega

/-! ### The memory of a state -/

def Sym.space (s : Sym) : Space := ⟨s.mem,s.high,s.loose⟩

def Sym.laid (s : Sym) (sp : Space) : Sym := {s with mem := sp.mem, high := sp.high, loose := sp.loose}

/-- The memory has only literal places. -/
def Sym.flat (s : Sym) : Bool := s.high.isEmpty && !s.loose

/-- The next `k` bytes from an address on, the memory after they were read, and what this adds to its price. -/
def Sym.view (s : Sym) (off : W) (k : Nat) : Option (Mem × Space × Nat) :=
  if k = 0 then some ([],s.space,0) else
  match off.seat s.path with
  | some x => (s.space.look s.path x k).map fun (m,t) => (m,t,s.space.rise s.path x k)
  | none => none

/-- The memory after `d` was written at an address, and what this adds to its price. -/
def Sym.fill (s : Sym) (off : W) (d : Mem) : Option (Space × Nat) :=
  if d.size = 0 then some (s.space,0) else
  match off.seat s.path with
  | some x => (s.space.write s.path x d).map fun t => (t,s.space.rise s.path x d.size)
  | none => none

theorem Sym.flat_eq {s : Sym} (h : s.flat = true) : s.high = [] ∧ s.loose = false := by
  simp only [Sym.flat,Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true'] at h; exact h

theorem Sym.view_den (wf : ρ.WF) {s : Sym} (holds : s.holds ρ) {b : Bytes} (h : s.space.Is ρ b) {off : W} {k g : Nat}
    {m : Mem} {t : Space} (e : s.view off k = some (m,t,g)) : m.den ρ = slice b (off.den ρ) k ∧
      t.Is ρ (Storage.extend b (off.den ρ) k) ∧ expand b (off.den ρ) k ≤ g := by
  unfold Sym.view at e
  split at e
  · next z =>
    cases e; subst z
    refine ⟨by simp [Mem.den,slice],?_,Nat.le_of_eq (ite_eq_left rfl)⟩
    unfold Storage.extend; rw [ite_eq_left (.inl rfl)]; exact h
  split at e <;> try contradiction
  next x seat =>
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨⟨m',t'⟩,e,rfl,rfl,rfl⟩ := e
  rw [W.seat_den wf holds seat]
  have := Space.look_den wf holds h e
  exact ⟨this.1,this.2,Space.rise_le wf holds h x (Nat.le_refl _)⟩

theorem whole_den {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) {x : MemPos} {n : W} {f : Buf}
    (e : wholeRoom m x n hs = some f) : slice b (placeDen ρ x) (n.den ρ) = ρ.buf f := by
  induction hs with
  | nil => contradiction
  | cons r rs ih =>
    unfold wholeRoom at e
    split at e
    · next c =>
      cases e
      obtain ⟨size,len,off,place⟩ := c
      obtain ⟨_,_,here,_⟩ := h
      rw [place,len,off,size,show slice (ρ.buf r.buf) (W.den ρ (.lit 0)) (W.den ρ (.size r.buf)) = ρ.buf r.buf by
        change slice (ρ.buf r.buf) (0 % modulus) (ρ.buf r.buf).length = _
        simp [slice]] at here
      rw [size]
      refine List.ext_getElem? fun i => ?_
      rw [slice_get]
      change (if i < (ρ.buf r.buf).length then _ else _) = _
      split
      · next lt => rw [here i lt,List.getElem?_eq_getElem lt]; rfl
      · next ge => rw [List.getElem?_eq_none (by omega)]
    · exact ih h.1 e

theorem whole_fits {m : Mem} {b : Bytes} {hs : List Room} (h : Rooms ρ m b hs) {x : MemPos} {n : W} {f : Buf}
    (e : wholeRoom m x n hs = some f) (some_ : n.den ρ ≠ 0) : placeDen ρ x + n.den ρ ≤ b.length := by
  induction hs with
  | nil => contradiction
  | cons r rs ih =>
    unfold wholeRoom at e
    split at e
    · next c =>
      obtain ⟨_,len,_,place⟩ := c
      obtain ⟨_,_,here,_⟩ := h
      have := BytesAt.lt here (i := n.den ρ - 1) (by rw [slice_length,len]; omega)
      rw [place] at this; omega
    · exact ih h.1 e

theorem Sym.fill_den (wf : ρ.WF) {s : Sym} (holds : s.holds ρ) {b : Bytes} (h : s.space.Is ρ b) {off : W} {d : Mem}
    {g : Nat} {t : Space} (e : s.fill off d = some (t,g)) : t.Is ρ (put b (off.den ρ) (d.den ρ)) ∧
      expand b (off.den ρ) d.size ≤ g := by
  unfold Sym.fill at e
  split at e
  · next z =>
    cases e
    have : d.den ρ = [] := List.eq_nil_of_length_eq_zero (by rw [Mem.den_length]; exact z)
    rw [this,z]; exact ⟨h,Nat.le_of_eq (ite_eq_left rfl)⟩
  split at e <;> try contradiction
  next x seat =>
  simp only [Option.map_eq_some_iff,Prod.mk.injEq] at e
  obtain ⟨t',e,rfl,rfl⟩ := e
  rw [W.seat_den wf holds seat]
  exact ⟨Space.write_den wf holds h e,Space.rise_le wf holds h x (Nat.le_refl _)⟩

end Hence.Core.Exec
