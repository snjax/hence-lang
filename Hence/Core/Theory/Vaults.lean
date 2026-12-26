import Hence.Core.Theory.Group
import Hence.Core.Theory.Words

/-!
A vault with virtual shares does not pay for the inflation attack. `Told.no_gain` is the theorem in whole numbers, for any
number `V` of virtual shares. Before it stands the same with rational numbers: the group gains at most
`n * p₁ + r - V * (p₁ - p₀)`, where `p₀` and `p₁` are the prices of a share at the start and at the end, `n` counts the
deposits of the others and `r` their redemptions.
-/
namespace Hence.Core.Spec
namespace Rounded

structure Vault where
  assets : Rat
  /-- Shares of the group and of all others. -/
  mine : Rat
  theirs : Rat
  /-- What the group has taken out minus what it has paid in. -/
  out : Rat := 0
  /-- Deposits and redemptions of the others. -/
  n : Rat := 0
  r : Rat := 0

/-- `p` is the price of a share. -/
def Vault.Price (V : Rat) (s : Vault) (p : Rat) : Prop := s.assets + 1 = p * (s.mine + s.theirs + V)

/-- One call. `p` is the price before it. Rounding is always against the caller, by less than one unit of what they get. -/
inductive Call (V : Rat) (p : Rat) : Vault → Vault → Prop
  | deposit {s x m} : 0 ≤ m → m * p ≤ x → Call V p s {s with assets := s.assets + x, mine := s.mine + m, out := s.out - x}
  | redeem {s y u} : 0 ≤ u → u ≤ s.mine → y ≤ u * p → Call V p s {s with assets := s.assets - y, mine := s.mine - u, out := s.out + y}
  | give {s x} : 0 ≤ x → Call V p s {s with assets := s.assets + x, out := s.out - x}
  | deposited {s x m} : 0 ≤ m → m * p ≤ x → x ≤ (m + 1) * p →
      Call V p s {s with assets := s.assets + x, theirs := s.theirs + m, n := s.n + 1}
  | redeemed {s y u} : 0 ≤ u → u ≤ s.theirs → y ≤ u * p → u * p ≤ y + 1 →
      Call V p s {s with assets := s.assets - y, theirs := s.theirs - u, r := s.r + 1}

inductive Calls (V : Rat) : Vault → Rat → Vault → Rat → Prop
  | none {s p} : Calls V s p s p
  | more {s p t q u p'} : Calls V s p t q → Call V q t u → u.Price V p' → Calls V s p u p'

/-- What holds after every history. The last line says how much the others can have lost. -/
structure Good (V : Rat) (s : Vault) (p : Rat) (t : Vault) (q : Rat) : Prop where
  price : t.Price V q
  mine : 0 ≤ t.mine
  theirs : 0 ≤ t.theirs
  n : 0 ≤ t.n
  up : p ≤ q
  lost : (t.assets + t.out) - (s.assets + s.out) + s.theirs * p ≤ (t.theirs + (t.n - s.n)) * q + (t.r - s.r)
  after : s.n ≤ t.n

/-- The price of a share does not fall in a call that rounds against the caller. -/
theorem price_up {p q b q₁ : Rat} (new : b = q * q₁) (pos : 0 < q₁) (h : p * q₁ ≤ b) : p ≤ q := by
  rw [new] at h
  exact Rat.le_of_mul_le_mul_right h pos

theorem Call.good {V : Rat} (hV : 0 < V) {s t u : Vault} {p q p' : Rat} (g : Good V s p t q) (c : Call V q t u)
    (new : u.Price V p') : Good V s p u p' := by
  have ⟨price, mine, theirs, n, up, lost, after⟩ := g
  have total : 0 < u.mine + u.theirs + V := by cases c <;> simp <;> grind
  have step : q ≤ p' := by
    refine price_up new total ?_
    unfold Vault.Price at price
    cases c <;> simp <;> grind
  have more : 0 ≤ u.theirs + (u.n - s.n) := by cases c <;> simp <;> grind
  have grown := Rat.mul_le_mul_of_nonneg_left step more
  refine ⟨new, ?_, ?_, ?_, by grind, ?_, ?_⟩
  all_goals cases c <;> simp at * <;> grind

theorem Calls.good {V : Rat} (hV : 0 < V) {s t : Vault} {p q : Rat} (h : Calls V s p t q) (start : s.Price V p)
    (hm : 0 ≤ s.mine) (ho : 0 ≤ s.theirs) (hn : 0 ≤ s.n) : Good V s p t q := by
  induction h with
  | none => exact ⟨start, hm, ho, hn, Rat.le_refl, by grind, Rat.le_refl⟩
  | more _ c new ih => exact c.good hV ih new

/-- The gain of the group, with its shares counted at the price of the moment. -/
theorem gain_le {V : Rat} (hV : 0 < V) {s t : Vault} {p q : Rat} (h : Calls V s p t q) (start : s.Price V p)
    (hm : 0 ≤ s.mine) (ho : 0 ≤ s.theirs) (hn : 0 ≤ s.n) :
    (t.out + t.mine * q) - (s.out + s.mine * p) ≤ (t.n - s.n) * q + (t.r - s.r) - V * (q - p) := by
  have g := h.good hV start hm ho hn
  have a := g.price; have b := g.lost
  unfold Vault.Price at a start
  grind

/-- From the empty vault, with fewer than `V` deposits of others and none of their redemptions, the group gains less than
    one unit of the token, whatever it does. Tokens move in whole units, so without shares left it has gained nothing. -/
theorem no_inflation {V : Rat} (hV : 0 < V) {t : Vault} {q : Rat} (h : Calls V ⟨0, 0, 0, 0, 0, 0⟩ V⁻¹ t q)
    (few : t.n < V) (still : t.r = 0) : t.out + t.mine * q < 1 := by
  have e : V * V⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have start : Vault.Price V ⟨0, 0, 0, 0, 0, 0⟩ V⁻¹ := by
    unfold Vault.Price; simp; grind
  have g := gain_le hV h start (by simp) (by simp) (by simp)
  have up := (h.good hV start (by simp) (by simp) (by simp)).up
  have pos : 0 < q := by
    have : 0 < V⁻¹ := Rat.inv_pos.mpr hV
    grind
  have := Rat.mul_lt_mul_of_pos_right few pos
  simp only at g
  grind

end Rounded

/-- What a vault writes down. -/
structure Books where
  assets : Nat
  supply : Nat
  shares : Nat → Nat

/-- One call by `who` that brings `x` and takes `y`, rounded against the caller. A gift of 0 is a call that changes nothing. -/
inductive Trade (V who : Nat) (a : Books) : Nat → Nat → Books → Prop
  | deposit {b x m} : m * (a.assets + 1) ≤ x * (a.supply + V) → x * (a.supply + V) ≤ (m+1) * (a.assets + 1) →
      b.assets = a.assets + x → b.supply = a.supply + m → (∀ k, b.shares k = a.shares k + if k = who then m else 0) → Trade V who a x 0 b
  | redeem {b y u} : y * (a.supply + V) ≤ u * (a.assets + 1) → y ≤ a.assets → u ≤ a.shares who → u ≤ a.supply →
      b.assets = a.assets - y → b.supply = a.supply - u → (∀ k, b.shares k = a.shares k - if k = who then u else 0) → Trade V who a 0 y b
  | gift {b x} : b.assets = a.assets + x → b.supply = a.supply → (∀ k, b.shares k = a.shares k) → Trade V who a x 0 b

/-- The accounts of `G` trade as they like. All others only deposit, `n` times. `out` is what `G` took minus what it paid. -/
inductive Told (V : Nat) (G : List Nat) : Nat → Int → Books → Prop
  | start {a} : a.assets = 0 → a.supply = 0 → (∀ k, a.shares k = 0) → Told V G 0 0 a
  | ours {n out a who x y b} : Told V G n out a → who ∈ G → Trade V who a x y b → Told V G n (out + (y - x)) b
  | theirs {n out a who x m b} : Told V G n out a → who ∉ G → m * (a.assets + 1) ≤ x * (a.supply + V) → x * (a.supply + V) ≤ (m+1) * (a.assets + 1) →
      b.assets = a.assets + x → b.supply = a.supply + m → (∀ k, b.shares k = a.shares k + if k = who then m else 0) → Told V G (n+1) out b

namespace Books
variable {V : Nat}

def price (V : Nat) (a : Books) : Rat := (a.assets + 1) / (a.supply + V)
/-- The books as the group sees them. -/
def seen (G : List Nat) (n : Nat) (out : Int) (a : Books) : Rounded.Vault :=
  ⟨a.assets, holding G a.shares, a.supply - holding G a.shares, out, n, 0⟩

theorem below (hV : 0 < V) (a : Books) : (0:Rat) < a.supply + V := by
  have : (0:Rat) ≤ a.supply := Rat.natCast_nonneg
  have : (0:Rat) < V := Rat.natCast_pos.mpr hV
  grind
theorem price_mul (hV : 0 < V) (a : Books) : price V a * (a.supply + V) = a.assets + 1 :=
  Rat.div_mul_cancel (by have := below hV a; grind)
theorem seen_price (hV : 0 < V) {G n out a} : (seen G n out a).Price V (price V a) := by
  have := price_mul hV a
  unfold Rounded.Vault.Price seen; grind
theorem le_price (hV : 0 < V) {a : Books} {y u : Nat} (h : y * (a.supply + V) ≤ u * (a.assets + 1)) : (y:Rat) ≤ u * price V a := by
  have h : ((y * (a.supply + V) : Nat) : Rat) ≤ ((u * (a.assets + 1) : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  push_cast at h
  refine Rat.le_of_mul_le_mul_right (c := (a.supply:Rat) + V) ?_ (below hV a)
  rw [Rat.mul_assoc, price_mul hV]; exact h
theorem price_le (hV : 0 < V) {a : Books} {x m : Nat} (h : m * (a.assets + 1) ≤ x * (a.supply + V)) : (m:Rat) * price V a ≤ x := by
  have h : ((m * (a.assets + 1) : Nat) : Rat) ≤ ((x * (a.supply + V) : Nat) : Rat) := Rat.natCast_le_natCast.mpr h
  push_cast at h
  refine Rat.le_of_mul_le_mul_right (c := (a.supply:Rat) + V) ?_ (below hV a)
  rw [Rat.mul_assoc, price_mul hV]; exact h
end Books
open Books

theorem cast_sub {x y : Nat} (h : y ≤ x) : ((x - y : Nat) : Rat) = x - y := by
  have : ((x - y : Nat) : Rat) + y = x := by rw [← Rat.natCast_add, Nat.sub_add_cancel h]
  grind
theorem seen_eq {G} {n : Nat} {out : Int} {a : Books} {v : Rounded.Vault} (h1 : v.assets = a.assets) (h2 : v.mine = holding G a.shares)
    (h3 : v.theirs = (a.supply:Rat) - holding G a.shares) (h4 : v.out = out) (h5 : v.n = n) (h6 : v.r = 0) : v = seen G n out a := by
  cases v; simp only [seen, Rounded.Vault.mk.injEq]; exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem Told.sane {V : Nat} {G : List Nat} (hV : 0 < V) (nd : G.Nodup) {n out a} (h : Told V G n out a) :
    holding G a.shares ≤ a.supply ∧ Rounded.Good V ⟨0, 0, 0, 0, 0, 0⟩ (V:Rat)⁻¹ (seen G n out a) (price V a) := by
  have posV : (0:Rat) < V := Rat.natCast_pos.mpr hV
  have next {n out a n' out' b v} (good : Rounded.Good V ⟨0, 0, 0, 0, 0, 0⟩ (V:Rat)⁻¹ (seen G n out a) (price V a))
      (c : Rounded.Call V (price V a) (seen G n out a) v) (e : v = seen G n' out' b) :
      Rounded.Good V ⟨0, 0, 0, 0, 0, 0⟩ (V:Rat)⁻¹ (seen G n' out' b) (price V b) := by
    subst e; exact c.good posV good (seen_price hV)
  induction h with
  | @start a h1 h2 h3 =>
    have z : holding G a.shares = 0 := by
      rw [holding_same (f := fun _ => 0) h3]; simp [holding, List.map_const', List.sum_replicate_nat]
    have p : price V a = (V:Rat)⁻¹ := by simp [price, h1, h2, Rat.div_def]; rw [Rat.zero_add, Rat.zero_add, Rat.one_mul]
    have e : seen G 0 0 a = ⟨0, 0, 0, 0, 0, 0⟩ := by simp [seen, z, h1, h2]; grind
    refine ⟨by omega, ?_⟩
    rw [p, e]
    have := Rat.mul_inv_cancel (V:Rat) (by grind)
    exact (Rounded.Calls.none (V := V)).good posV (by simp [Rounded.Vault.Price]; grind) (by simp) (by simp) (by simp)
  | @ours n out a who x y b _ mem t ih =>
    have ⟨le,good⟩ := ih
    cases t with
    | @deposit _ _ m lo _ hA hS hs =>
      have one := holding_one (f := a.shares) (g := b.shares) (x := who) (fun k ne => by simp [hs, ne]) nd mem
      have here := hs who; simp only [ite_true] at here
      have H : holding G b.shares = holding G a.shares + m := by omega
      refine ⟨by omega, next good (.deposit (x := x) (m := m) Rat.natCast_nonneg (price_le hV lo)) ?_⟩
      have H := congrArg (Nat.cast (R := Rat)) H; push_cast at H
      refine seen_eq ?_ ?_ ?_ ?_ ?_ rfl <;> simp only [seen, hA, hS] <;> (try rw [cast_sub ‹_›]) <;> push_cast <;> grind
    | @redeem _ _ u lo h1 h2 h3 hA hS hs =>
      have one := holding_one (f := a.shares) (g := b.shares) (x := who) (fun k ne => by simp [hs, ne]) nd mem
      have here := hs who; simp only [ite_true] at here
      have H : holding G b.shares + u = holding G a.shares := by omega
      refine ⟨by omega, next good (.redeem (y := y) (u := u) Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr (by omega)) (le_price hV lo)) ?_⟩
      have H := congrArg (Nat.cast (R := Rat)) H; push_cast at H
      refine seen_eq ?_ ?_ ?_ ?_ ?_ rfl <;> simp only [seen, hA, hS] <;> (try rw [cast_sub ‹_›]) <;> push_cast <;> grind
    | gift hA hS hs =>
      have H : holding G b.shares = holding G a.shares := holding_same hs
      refine ⟨by omega, next good (.give (x := x) Rat.natCast_nonneg) ?_⟩
      have H := congrArg (Nat.cast (R := Rat)) H
      refine seen_eq ?_ ?_ ?_ ?_ ?_ rfl <;> simp only [seen, hA, hS] <;> (try rw [cast_sub ‹_›]) <;> push_cast <;> grind
  | @theirs n out a who x m b _ mem lo hi hA hS hs ih =>
    have ⟨le,good⟩ := ih
    have H : holding G b.shares = holding G a.shares := holding_out mem fun k ne => by simp [hs, ne]
    have hi := le_price hV (y := x) (u := m+1) hi
    push_cast at hi
    refine ⟨by omega, next good (.deposited (x := x) (m := m) Rat.natCast_nonneg (price_le hV lo) hi) ?_⟩
    have H := congrArg (Nat.cast (R := Rat)) H
    refine seen_eq ?_ ?_ ?_ ?_ ?_ rfl <;> simp only [seen, hA, hS] <;> (try rw [cast_sub ‹_›]) <;> push_cast <;> grind

/-- With fewer deposits of others than virtual shares, the group never has more tokens than at the start. -/
theorem Told.no_gain {V : Nat} {G : List Nat} (nd : G.Nodup) {n out a} (h : Told V G n out a) (few : n < V) : out ≤ 0 := by
  have hV : 0 < V := by omega
  have g := (h.sane hV nd).2
  have few : (n:Rat) < V := by exact_mod_cast few
  have posV : (0:Rat) < V := Rat.natCast_pos.mpr hV
  have := g.price; have := g.lost; have := g.up; have := g.mine; have := g.theirs
  have pos : (0:Rat) < price V a := by have := Rat.inv_pos.mpr posV; grind
  have := Rat.mul_lt_mul_of_pos_right few pos
  have := Rat.mul_nonneg g.mine (Rat.le_of_lt pos)
  have := Rat.mul_inv_cancel (V:Rat) (by grind)
  have lt : (out:Rat) < 1 := by
    unfold Rounded.Vault.Price seen at *; simp only at *; grind
  have : out < 1 := by exact_mod_cast lt
  omega

end Hence.Core.Spec
