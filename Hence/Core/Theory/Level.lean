import Hence.Core.Theory.Pools

/-!
The level of a StableSwap pool, without real numbers. `S` is the sum of the balances and `Q` is `n^n` times their product.
With the amplification `A`, `c = n*A` for the pools of Curve, the level is the root `D` of
`D^(n+1) + c*D*Q = (c*S + D) * Q`. A contract rounds it, so a trade shows only that a whole number `D` lies between the levels
before and after. That is enough: such facts can be chained, and a pool cannot lose one coin without getting another.

An import writes these inequalities out as a definition with the name that the curve has in the source, so
`Above` and `Below` match them.
-/
namespace Hence.Core.Spec.Level

/-- `level >= D` and `level <= D`, as the import writes them. -/
def Above (m c S Q D : Nat) : Prop := D^m + c*D*Q ≤ (c*S + D) * Q
def Below (m c S Q D : Nat) : Prop := (c*S + D) * Q ≤ D^m + c*D*Q

variable {m c S Q S' Q' S'' Q'' D E : Nat}

theorem pow_lt (hm : m ≠ 0) (h : D < E) : D^m < E^m := Nat.pow_lt_pow_left h hm

/-- With the same balances a larger number is further above the level. -/
theorem Below.above_le (hm : m ≠ 0) (hc : 0 < c) (b : Below m c S Q D) (a : Above m c S Q E) : E ≤ D := by
  refine Nat.le_of_not_lt fun h => ?_
  have p := pow_lt hm h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  unfold Below at b; unfold Above at a
  grind

theorem Above.less (hc : 0 < c) (a : Above m c S Q E) (h : D ≤ E) : Above m c S Q D := by
  have p : D^m ≤ E^m := Nat.pow_le_pow_left h m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hc
  unfold Above at *
  grind

/-- Both with the slack `T = c*S + D - c*D`, which can be negative. -/
theorem above_iff : Above m c S Q D ↔ ((D^m : Nat) : Int) ≤ Q * (c*S + D - c*D : Int) := by
  unfold Above
  rw [← Int.ofNat_le]; push_cast; constructor <;> intro h <;> grind
theorem below_iff : Below m c S Q D ↔ (Q * (c*S + D - c*D : Int)) ≤ ((D^m : Nat) : Int) := by
  unfold Below
  rw [← Int.ofNat_le]; push_cast; constructor <;> intro h <;> grind

theorem Above.slack (pos : 0 < D) (a : Above m c S Q D) : (0:Int) < Q ∧ (0:Int) < c*S + D - c*D := by
  have p : (0:Int) < ((D^m : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos pos)
  have a := Int.lt_of_lt_of_le p (above_iff.mp a)
  have q : (0:Int) < Q := by
    rcases Nat.eq_zero_or_pos Q with z | z
    · subst z; simp at a
    · exact Int.ofNat_lt.mpr z
  exact ⟨q, Int.pos_of_mul_pos_right a q⟩

/-- More of any coin does not lower the level. -/
theorem Above.more (pos : 0 < D) (a : Above m c S Q D) (hS : S ≤ S') (hQ : Q ≤ Q') : Above m c S' Q' D := by
  have ⟨q, t⟩ := a.slack pos
  have hs : (c*S : Int) ≤ c*S' := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hS) (Int.natCast_nonneg _)
  exact above_iff.mpr (Int.le_trans (above_iff.mp a)
    (Int.mul_le_mul (Int.ofNat_le.mpr hQ) (by omega) (by omega) (Int.natCast_nonneg _)))

theorem Below.fewer (b : Below m c S Q D) (hS : S' ≤ S) (hQ : Q' ≤ Q) : Below m c S' Q' D := by
  have h := below_iff.mp b
  apply below_iff.mpr
  have s : (c*S' : Int) ≤ c*S := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hS) (Int.natCast_nonneg c)
  by_cases t : (0:Int) ≤ c*S' + D - c*D
  · have one := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hQ) t
    have two : (Q * (c*S' + D - c*D) : Int) ≤ Q * (c*S + D - c*D) := Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg Q)
    omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg Q') (show (c*S' + D - c*D : Int) ≤ 0 by omega)
    omega

/-- The level has not fallen: nothing has become less, or some whole number lies between the levels before and after. -/
def Kept (m c : Nat) (S Q S' Q' : Nat) : Prop := (S ≤ S' ∧ Q ≤ Q') ∨ ∃ D, 0 < D ∧ Below m c S Q D ∧ Above m c S' Q' D

theorem Kept.trans (hm : m ≠ 0) (hc : 0 < c) (h : Kept m c S Q S' Q') (g : Kept m c S' Q' S'' Q'') : Kept m c S Q S'' Q'' := by
  rcases h with ⟨s, q⟩ | ⟨D, pos, b, a⟩ <;> rcases g with ⟨s', q'⟩ | ⟨E, pos', b', a'⟩
  · exact .inl ⟨Nat.le_trans s s', Nat.le_trans q q'⟩
  · exact .inr ⟨E, pos', b'.fewer s q, a'⟩
  · exact .inr ⟨D, pos, b, a.more pos s' q'⟩
  · exact .inr ⟨D, pos, b, a'.less hc (b'.above_le hm hc a)⟩

/-- No free coins: if neither the sum nor the product has grown, the sum is the same. -/
theorem Kept.no_free (hc : 0 < c) (h : Kept m c S Q S' Q') (hS : S' ≤ S) (hQ : Q' ≤ Q) : S' = S := by
  rcases h with ⟨s, _⟩ | ⟨D, pos, b, a⟩
  · omega
  refine Nat.le_antisymm hS (Nat.le_of_not_lt fun less => ?_)
  have ⟨q, t⟩ := a.slack pos
  have hs : (c*S' : Int) < c*S := Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr less) (Int.ofNat_lt.mpr hc)
  have one : (Q' * (c*S' + D - c*D) : Int) < Q' * (c*S + D - c*D) := Int.mul_lt_mul_of_pos_left (by omega) q
  have two : (Q' * (c*S + D - c*D) : Int) ≤ Q * (c*S + D - c*D) :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hQ) (by omega)
  have := above_iff.mp a; have := below_iff.mp b
  omega

/-- The entry of a list, as a function on its places. -/
@[simp] def pick {n : Nat} (xs : List Nat) (k : Fin n) : Nat := xs.getD k 0

/-! ### Any curve

What a curve needs so that trades along it give nothing away. `le x D` and `ge x D` compare the level of the balances `x` with `D`. -/

structure Laws (n : Nat) (le ge : (Fin n → Nat) → Nat → Prop) : Prop where
  more : ∀ {x y D}, (∀ k, x k ≤ y k) → 0 < D → ge x D → ge y D
  fewer : ∀ {x y D}, (∀ k, x k ≤ y k) → le y D → le x D
  meet : ∀ {x D E}, le x D → ge x E → E ≤ D
  less : ∀ {x D E}, E ≤ D → ge x D → ge x E
  strict : ∀ {x y D}, (∀ k, y k ≤ x k) → 0 < D → le x D → ge y D → ∀ k, x k ≤ y k
  pos : ∀ {x D}, le x D → (∀ k, 0 < x k) → 0 < D

/-- The level has not fallen: no balance has, or a whole number lies between the levels before and after. -/
def Rises (le ge : (Fin n → Nat) → Nat → Prop) (x y : Fin n → Nat) : Prop := (∀ k, x k ≤ y k) ∨ ∃ D, 0 < D ∧ le x D ∧ ge y D

namespace Laws
variable {n : Nat} {le ge : (Fin n → Nat) → Nat → Prop} {x y z : Fin n → Nat}

theorem refl : Rises le ge x x := .inl fun _ => Nat.le_refl _
theorem trans (L : Laws n le ge) (h : Rises le ge x y) (g : Rises le ge y z) : Rises le ge x z := by
  rcases h with h | ⟨D,pos,b,a⟩ <;> rcases g with g | ⟨E,pos',b',a'⟩
  · exact .inl fun k => Nat.le_trans (h k) (g k)
  · exact .inr ⟨E,pos',L.fewer h b',a'⟩
  · exact .inr ⟨D,pos,b,L.more g pos a⟩
  · exact .inr ⟨D,pos,b,L.less (L.meet b' a) a'⟩
theorem no_free (L : Laws n le ge) (h : Rises le ge x y) (less : ∀ k, y k ≤ x k) : ∀ k, x k ≤ y k := by
  rcases h with h | ⟨D,pos,b,a⟩
  · exact h
  · exact L.strict less pos b a

/-- A trade. `x` are the balances before and `y` those after it. The method has found a number `D` not below the level of `x`, and with
    the balances `m` the level is still `D`. Either no balance falls, or they stay above `m`. -/
theorem rises (L : Laws n le ge) {m : Fin n → Nat} {D : Nat} (some : ∀ k, 0 < x k) (low : le x D) (high : ge m D)
    (rest : ¬(∀ k, x k ≤ y k) → ∀ k, m k ≤ y k) : Rises le ge x y :=
  Classical.byCases .inl fun h => .inr ⟨D,L.pos low some,low,L.more (rest h) (L.pos low some) high⟩

/-- The curve of StableSwap, with the sum `S` and the product `Q` of the balances. -/
theorem stable {m c : Nat} {S Q : (Fin n → Nat) → Nat} (hm : m ≠ 0) (hc : 0 < c)
    (hS : ∀ {x y}, (∀ k, x k ≤ y k) → S x ≤ S y) (hQ : ∀ {x y}, (∀ k, x k ≤ y k) → Q x ≤ Q y)
    (one : ∀ {x y}, (∀ k, y k ≤ x k) → S x ≤ S y → ∀ k, x k ≤ y k)
    (some : ∀ {x}, (∀ k, 0 < x k) → 0 < S x ∧ 0 < Q x) :
    Laws n (fun x D => Below m c (S x) (Q x) D) (fun x D => Above m c (S x) (Q x) D) where
  more h pos a := a.more pos (hS h) (hQ h)
  fewer h b := b.fewer (hS h) (hQ h)
  meet b a := b.above_le hm hc a
  less h a := a.less hc h
  strict less pos b a := one less (Nat.le_of_eq (Kept.no_free hc (.inr ⟨_,pos,b,a⟩) (hS less) (hQ less)).symm)
  pos b h := by
    refine Nat.pos_of_ne_zero fun zero => ?_
    subst zero
    have ⟨s,q⟩ := some h
    have := Nat.mul_pos (Nat.mul_pos hc s) q
    simp only [Below,Nat.zero_pow (Nat.pos_of_ne_zero hm),Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at b
    omega

/-- The same curve, written in another way. -/
theorem same {le' ge' : (Fin n → Nat) → Nat → Prop} (L : Laws n le' ge') (hl : ∀ x D, le x D ↔ le' x D) (hg : ∀ x D, ge x D ↔ ge' x D) :
    Laws n le ge := by
  have : le = le' := by funext x D; exact propext (hl x D)
  subst this
  have : ge = ge' := by funext x D; exact propext (hg x D)
  subst this
  exact L

/-- A curve that compares a value of the balances, such as their product, with `D`. -/
theorem value {f : (Fin n → Nat) → Nat} (mono : ∀ {x y}, (∀ k, x k ≤ y k) → f x ≤ f y)
    (strict : ∀ {x y}, (∀ k, y k ≤ x k) → 0 < f y → f x ≤ f y → ∀ k, x k ≤ y k) (some : ∀ {x}, (∀ k, 0 < x k) → 0 < f x) :
    Laws n (fun x D => f x ≤ D) (fun x D => D ≤ f x) where
  more h _ a := Nat.le_trans a (mono h)
  fewer h b := Nat.le_trans (mono h) b
  meet b a := Nat.le_trans a b
  less h a := Nat.le_trans h a
  strict less pos b a := strict less (Nat.lt_of_lt_of_le pos a) (Nat.le_trans b a)
  pos b h := Nat.lt_of_lt_of_le (some h) b
end Laws

/-- Trades along a curve. `A` is its parameter, such as the amplification, and `B` are the balances that it takes, such as the reserves
    in a common unit. -/
theorem no_arbitrage_of_level {p : Core.Spec} [OneCallAtATime p] [M : Model p] {n : Nat} {tokens : List (M.State → Address)}
    {methods : List String} {S : M.State → Prop} {R : Fin tokens.length → M.State → Nat} {B : M.State → Fin n → Nat} {A : M.State → Nat}
    {le ge : Nat → (Fin n → Nat) → Nat → Prop}
    (laws : ∀ a, M.Valid a → Laws n (le (A a)) (ge (A a)))
    (scaled : ∀ a b, (∀ i, R i b ≤ R i a) → ∀ k, B b k ≤ B a k) (back : ∀ a b, (∀ k, B a k ≤ B b k) → ∀ i, R i a ≤ R i b)
    (books : ∀ G a c m xs b, M.Step a c m xs b → m ∈ methods → M.Valid a → S a → c.self ∉ G → c.sender ∈ G → ∀ i : Fin tokens.length,
      tokens[i] b = tokens[i] a ∧ moved G (tokens[i] a) c (xs.map (·.request)) ≤ R i a - R i b)
    (keeps : ∀ a c m xs b, M.Step a c m xs b → m ∈ methods → M.Valid a → S a →
      S b ∧ A b = A a ∧ Rises (le (A a)) (ge (A a)) (B a) (B b)) : NoArbitrageBy p tokens methods S := by
  intro h n G alone only begins kept
  have := no_arbitrage_of (M := M) (T := fun i => tokens[i]) (R := R) (I := M.Valid) (S := S) (kind := (· ∈ methods))
    (K := fun a b => A b = A a ∧ Rises (le (A a)) (ge (A a)) (B a) (B b)) (fun _ _ _ v => v) (fun _ _ _ _ _ _ v _ => v)
    (fun a c m xs b s k v i => (keeps a c m xs b s k v i).1) books (fun _ => ⟨rfl,Laws.refl⟩)
    (fun a b d v _ ⟨x,r⟩ ⟨y,q⟩ => ⟨y.trans x,(laws a v).trans r (x ▸ q)⟩) (fun a c m xs b s k v i => (keeps a c m xs b s k v i).2)
    (fun a b v _ _ ⟨_,r⟩ less => back a b ((laws a v).no_free r (scaled a b less)))
    h n G alone only begins (fun i => kept _ (List.getElem_mem _))
  intro t mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  exact this ⟨i,lt⟩

/-- Sums, products and powers grow with each balance. -/
macro "grows" h:term:max : tactic => `(tactic| (
  repeat' first
    | exact $h _ | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul | apply Nat.pow_le_pow_left))
/-- A positive product has positive factors. -/
macro "positive" h:term:max : tactic => `(tactic| (
  repeat' first
    | exact $h _ | decide | apply Nat.mul_pos | apply Nat.pow_pos | apply Nat.add_pos_left))

/-- A curve that is a sum of balances, or a product of them, rises only if one of them does. -/
theorem product_strict {a b c d : Nat} (h : c ≤ a) (g : d ≤ b) (pos : 0 < c*d) (e : a*b ≤ c*d) : a ≤ c ∧ b ≤ d := by
  have pc := Nat.pos_of_mul_pos_right pos
  have pd := Nat.pos_of_mul_pos_left pos
  constructor
  · refine Nat.le_of_not_lt fun l => ?_
    have := Nat.mul_lt_mul_of_pos_right l pd
    have := Nat.mul_le_mul_left a g; omega
  · refine Nat.le_of_not_lt fun l => ?_
    have := Nat.mul_lt_mul_of_pos_left l pc
    have := Nat.mul_le_mul_right b h; omega

/-- Finds the laws of a curve of the source, opened to its inequalities. `h` says that the factor of the sum is positive. -/
macro "level_laws " h:term:max : tactic => `(tactic| first
  | (refine Laws.stable (by decide) (by first | exact $h | exact Nat.mul_pos (by decide) $h) ?mono ?product ?one ?some
     case mono => intro x y h; grows h
     case product => intro x y h; grows h
     case one => intro x y h s; simp only [Fin.forall_fin_succ] at h ⊢; simp at *; omega
     case some => intro x h; constructor <;> positive h)
  | (refine Laws.value ?mono ?one ?some
     case mono => intro x y h; grows h
     case one =>
      intro x y h pos e
      simp only [Fin.forall_fin_succ] at h ⊢
      try simp only [Nat.mul_assoc] at pos e
      simp at *
      first
        | omega
        | (have a := product_strict h.1 h.2 (by simpa using pos) e; exact a)
        | (have a := product_strict h.1 (Nat.mul_le_mul h.2.1 h.2.2) (by simpa using pos) e
           have b := product_strict h.2.1 h.2.2 (Nat.pos_of_mul_pos_left (by simpa using pos)) a.2
           exact ⟨a.1,b⟩)
     case some => intro x h; positive h))

end Hence.Core.Spec.Level
