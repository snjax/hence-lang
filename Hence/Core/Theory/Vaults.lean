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

/-! ### From the calls of a contract -/

/-- What one call by `who` does to the vault, with the tokens that it moves for a group. -/
structure Trades (V : Nat) (c : Ctx) (token token' : Address) (asked : List (Request × Reply)) (a b : Books) : Prop where
  same : token' = token
  trade : ∃ x y : Nat, (∀ G, c.self ∉ G → moved G token c asked = if c.sender ∈ G then (y:Int) - x else 0) ∧ Trade V c.sender a x y b
structure Deposits (V : Nat) (c : Ctx) (token token' : Address) (asked : List (Request × Reply)) (a b : Books) : Prop where
  same : token' = token
  trade : ∃ x m : Nat, (∀ G, c.self ∉ G → moved G token c asked = if c.sender ∈ G then -(x:Int) else 0) ∧
    m * (a.assets + 1) ≤ x * (a.supply + V) ∧ x * (a.supply + V) ≤ (m+1) * (a.assets + 1) ∧
    b.assets = a.assets + x ∧ b.supply = a.supply + m ∧ ∀ k, b.shares k = a.shares k + if k = c.sender then m else 0

section
variable {V x y m u : Nat} {c : Ctx} {t t' : Address} {asked : List (Request × Reply)} {a b : Books} {name deposit : String}

/-- Shares for a deposit, rounded down. -/
theorem trades_deposit (hA : b.assets = a.assets + x) (hS : b.supply = a.supply + m)
    (hs : ∀ k, b.shares k = a.shares k + if k = c.sender then m else 0) (lo : m * (a.assets + 1) ≤ x * (a.supply + V))
    (hi : ∀ n, n * (a.assets + 1) ≤ x * (a.supply + V) → n ≤ m) (token : t' = t)
    (money : ∀ G, c.self ∉ G → moved G t c asked = if c.sender ∈ G then -(x:Int) else 0) :
    Trades V c t t' asked a b ∧ (name = deposit → Deposits V c t t' asked a b) := by
  have hi : x * (a.supply + V) ≤ (m+1) * (a.assets + 1) := by
    refine Nat.le_of_not_le fun h => ?_
    have := hi _ h; omega
  exact ⟨⟨token,x,0,fun G o => by rw [money G o]; simp,.deposit lo hi hA hS hs⟩,fun _ => ⟨token,x,m,money,lo,hi,hA,hS,hs⟩⟩
/-- Tokens for shares, rounded down. -/
theorem trades_redeem (hA : b.assets = a.assets - y) (hS : b.supply = a.supply - u)
    (hs : ∀ k, b.shares k = a.shares k - if k = c.sender then u else 0) (lo : y * (a.supply + V) ≤ u * (a.assets + 1))
    (h1 : y ≤ a.assets) (h2 : u ≤ a.shares c.sender) (h3 : u ≤ a.supply) (token : t' = t)
    (money : ∀ G, c.self ∉ G → moved G t c asked = if c.sender ∈ G then (y:Int) else 0) (other : name ≠ deposit) :
    Trades V c t t' asked a b ∧ (name = deposit → Deposits V c t t' asked a b) :=
  ⟨⟨token,0,y,fun G o => by rw [money G o]; simp,.redeem lo h1 h2 h3 hA hS hs⟩,fun e => (other e).elim⟩
/-- Tokens for nothing. -/
theorem trades_gift (hA : b.assets = a.assets + x) (hS : b.supply = a.supply) (hs : ∀ k, b.shares k = a.shares k) (token : t' = t)
    (money : ∀ G, c.self ∉ G → moved G t c asked = if c.sender ∈ G then -(x:Int) else 0) (other : name ≠ deposit) :
    Trades V c t t' asked a b ∧ (name = deposit → Deposits V c t t' asked a b) :=
  ⟨⟨token,x,0,fun G o => by rw [money G o]; simp,.gift hA hS hs⟩,fun e => (other e).elim⟩
/-- Nothing changes and no token moves. -/
theorem trades_nothing (hA : b.assets = a.assets) (hS : b.supply = a.supply) (hs : ∀ k, b.shares k = a.shares k) (token : t' = t)
    (money : ∀ G, c.self ∉ G → moved G t c asked = 0) (other : name ≠ deposit) :
    Trades V c t t' asked a b ∧ (name = deposit → Deposits V c t t' asked a b) :=
  trades_gift (x := 0) hA hS hs token (fun G o => by rw [money G o]; simp) other
end

theorem no_inflation_of_shares {p : Core.Spec} [OneCallAtATime p] [M : Model p] {A : M.State → Address} {B : M.State → Books}
    {deposit : String} {few V : Nat} (enough : few ≤ V)
    (born : ∀ c b, M.Created c [] b → (B b).assets = 0 ∧ (B b).supply = 0 ∧ ∀ k, (B b).shares k = 0)
    (each : ∀ a c m xs b, M.Step a c m xs b → Trades V c (A a) (A b) (xs.map (·.said)) (B a) (B b) ∧
      (m = deposit → Deposits V c (A a) (A b) (xs.map (·.said)) (B a) (B b))) :
    Spec.NoInflation p A deposit few := by
  intro h G only less
  have out := h.not_member G
  rw [Life.gain_alone]
  refine Int.le_trans (Int.sub_le_self _ paidIn_nonneg) ?_
  simp only [Life.others_alone,List.drop_zero,List.length_map,List.forall_mem_map] at only less
  generalize h.outside G = G at *
  have same : ∀ k, k ∈ G.eraseDups ↔ k ∈ G := fun k => List.mem_eraseDups
  have all : ∀ {cs : List Call} {s t : State}, Run p h.me s cs t → Valid p s → (∀ c ∈ cs, c.ctx.sender ∉ G → c.method = deposit) →
      ∀ n o, Told V G.eraseDups n o (B (M.view s)) → A (M.view t) = A (M.view s) ∧
        Told V G.eraseDups (n + (cs.filter fun c => c.ctx.sender ∉ G).length) (o + gainAlone G (A (M.view s)) cs) (B (M.view t)) := by
    intro cs s t run
    induction run with
    | nil => intro _ _ n o told; simpa [gainAlone] using told
    | @cons s t c cs fits rest ih =>
      intro valid only n o told
      have ⟨after,step⟩ := fits.step valid
      have ⟨⟨token,x,y,money,trade⟩,dep⟩ := each _ _ _ _ _ step
      have self : c.ctx.self ∉ G := fits.self ▸ out
      have only' := fun d m => only d (List.mem_cons_of_mem _ m)
      by_cases mem : c.ctx.sender ∈ G
      · have := Told.ours told ((same _).mpr mem) trade
        have ⟨t1,t2⟩ := ih after only' _ _ this
        have g := money G self
        rw [Call.requests,ite_eq_left mem] at g
        rw [token] at t1 t2
        refine ⟨t1,?_⟩
        change c.toEntered.gain G _ = _ at g
        simp only [gainAlone,List.map_cons,List.sum_cons,g]
        simpa [mem,gainAlone,Int.add_assoc] using t2
      · have ⟨_,x,m,money,lo,hi,hA,hS,hs⟩ := dep (only c List.mem_cons_self mem)
        have := Told.theirs told (fun h => mem ((same _).mp h)) lo hi hA hS hs
        have ⟨t1,t2⟩ := ih after only' _ _ this
        have g := money G self
        rw [Call.requests,ite_eq_right mem] at g
        rw [token] at t1 t2
        refine ⟨t1,?_⟩
        change c.toEntered.gain G _ = _ at g
        simp only [gainAlone,List.map_cons,List.sum_cons,g]
        simpa [mem,gainAlone,Nat.add_assoc,Nat.add_comm 1] using t2
  have start := h.birth
  have ⟨h1,h2,h3⟩ := born _ _ start.2
  have ⟨token,told⟩ := all h.run start.1 (fun c m no => only c (by simp [m,no])) 0 0 (.start h1 h2 h3)
  have := told.no_gain (nodup_eraseDups G) (by omega)
  simpa [Life.now,token] using this

end Hence.Core.Spec
