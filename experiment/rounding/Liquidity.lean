import rounding.Pool

/-! A seeded pool with a permanently locked positive share and no deposit
fee. Freely circulating LP shares are integral. User funding is external. -/
namespace Rounding.Liquidity
open Pool Stable
noncomputable section

structure Supply where
  total : ℝ
  circulating : ℕ
  seed : (circulating:ℝ) < total

def locked (s : Supply) := s.total - s.circulating

theorem totalPos (s : Supply) : 0 < s.total := (Nat.cast_nonneg _).trans_lt s.seed

def mint (s : Supply) (m : ℝ) (hm : 0 ≤ m) : Supply where
  total := s.total + m
  circulating := s.circulating + ⌊m⌋₊
  seed := by rw [Nat.cast_add]; exact add_lt_add_of_lt_of_le s.seed (Nat.floor_le hm)

def burn (s : Supply) (n : ℕ) (hn : n ≤ s.circulating) : Supply where
  total := s.total - n
  circulating := s.circulating - n
  seed := by rw [Nat.cast_sub hn]; linarith [s.seed]

theorem mintLocked (s : Supply) (m : ℝ) (hm : 0 ≤ m) :
    locked (mint s m hm) - locked s = m - ⌊m⌋₊ ∧
    0 ≤ m - ⌊m⌋₊ ∧ m - ⌊m⌋₊ < 1 := by
  refine ⟨?_, sub_nonneg.mpr (Nat.floor_le hm), by linarith [Nat.lt_floor_add_one m]⟩
  simp only [locked, mint, Nat.cast_add]
  ring

theorem burnLocked (s : Supply) (n : ℕ) (hn : n ≤ s.circulating) :
    locked (burn s n hn) = locked s := by
  simp only [locked, burn, Nat.cast_sub hn]
  ring

structure Market where
  pool : Book
  shares : Supply

def scaledCoin (p : Params) (b : Book) (i : Coin) := b.atoms i * p.unit i
theorem scaledPos (p : Params) (b : Book) (i : Coin) : 0 < scaledCoin p b i :=
  mul_pos (b.funded _) (p.positive _)

def depth (p : Params) (b : Book) :=
  (root p.amp (scaledPos p b 0) (scaledPos p b 1) (scaledPos p b 2)).choose
theorem depthPos (p : Params) (b : Book) : 0 < depth p b :=
  (root p.amp (scaledPos p b 0) (scaledPos p b 1) (scaledPos p b 2)).choose_spec.1

def add (b : Book) (funds : Coin → ℕ) : Book where
  atoms i := b.atoms i + funds i
  funded i := add_pos_of_pos_of_nonneg (b.funded i) (Nat.cast_nonneg _)

def issuance (p : Params) (b : Market) (funds : Coin → ℕ) :=
  b.shares.total * depth p (add b.pool funds) / depth p b.pool - b.shares.total

-- Deposits preserve D per share even when the issued integer is rounded down.
theorem depthPerShare (p : Params) (b : Market) (funds : Coin → ℕ)
    (ok : 0 ≤ issuance p b funds) :
    depth p (add b.pool funds) * b.shares.total =
    depth p b.pool * (mint b.shares (issuance p b funds) ok).total := by
  simp only [mint, issuance, add_sub_cancel]
  rw [mul_div_cancel₀ _ (depthPos p b.pool).ne', mul_comm]

def claim (b : Market) (n : ℕ) (i : Coin) :=
  b.pool.atoms i * n / b.shares.total

def remove (b : Market) (n : ℕ) (ok : n ≤ b.shares.circulating) : Book where
  atoms i := b.pool.atoms i - claim b n i
  funded i := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (totalPos b.shares)).mpr
      (mul_lt_mul_of_pos_left ((Nat.cast_le.mpr ok).trans_lt b.shares.seed) (b.pool.funded i))

theorem assetsPerShare (b : Market) (n : ℕ) (ok : n ≤ b.shares.circulating) (i : Coin) :
    (remove b n ok).atoms i * b.shares.total =
    b.pool.atoms i * (burn b.shares n ok).total := by
  simp only [remove, claim, burn, sub_mul, div_mul_cancel₀ _ (totalPos b.shares).ne']
  ring

inductive Request
  | trade (call : Pool.Action)
  | deposit (funds : Coin → ℕ) (minimum : ℕ)
  | redeem (shares : ℕ)

inductive Result
  | trade (result : Pool.Status)
  | minted (shares : ℕ)
  | redeemed (shares : ℕ)
  | rejected

def step (p : Params) (b : Market) : Request → Market × Reply Result Coin ℝ
  | .trade call =>
    let (t,r) := Pool.step p b.pool call
    (⟨t,b.shares⟩, .trade r.1, r.2)
  | .deposit funds minimum =>
    let m := issuance p b funds
    if ok : 0 ≤ m ∧ 0 < ⌊m⌋₊ ∧ minimum ≤ ⌊m⌋₊ then
      (⟨add b.pool funds, mint b.shares m ok.1⟩, .minted ⌊m⌋₊, fun i => -(funds i : ℝ))
    else (b, .rejected, fun _ => 0)
  | .redeem n =>
    if ok : 0 < n ∧ n ≤ b.shares.circulating then
      (⟨remove b n ok.2, burn b.shares n ok.2⟩, .redeemed n, claim b n)
    else (b, .rejected, fun _ => 0)

def balance (b : Market) := b.pool.atoms

theorem conservation (p : Params) : Conserves (step p) balance := by
  intro b a i
  cases a with
  | trade call => exact Pool.conservation p b.pool call i
  | deposit funds minimum =>
    simp only [step, balance]
    split <;> simp [add]
  | redeem n =>
    simp only [step, balance]
    split <;> simp [remove]

theorem lockedStep (p : Params) (b : Market) (a : Request) :
    locked b.shares ≤ locked (step p b a).1.shares := by
  cases a with
  | trade => exact le_rfl
  | deposit funds minimum =>
    simp only [step]
    split
    · next ok =>
      have h := mintLocked b.shares (issuance p b funds) ok.1
      exact sub_nonneg.mp (h.1.symm ▸ h.2.1)
    · exact le_rfl
  | redeem n =>
    simp only [step]
    split
    · next ok => exact (burnLocked b.shares n ok.2).ge
    · exact le_rfl

theorem lockedHistory (p : Params) (b : Market) (actions : List Request) :
    locked b.shares ≤ locked (run (step p) b actions).1.shares := by
  induction actions generalizing b with
  | nil => exact le_rfl
  | cons a tail ih => exact (lockedStep p b a).trans (ih _)

theorem mixedHistory (p : Params) (v : Vault Market Coin)
    (calls : List ((Coin → ℕ) × Request)) :
    (run (interleave (step p)) v calls).2 =
    (run (step p) v.active (calls.map Prod.snd)).2.map settle :=
  (anyCredits (step p) v calls).trans
    (history (projection (step p)) (c := v) (s := v.active) rfl _).2

theorem mixedCovered (p : Params) (v : Vault Market Coin)
    (calls : List ((Coin → ℕ) × Request)) (i : Coin) :
    surplus balance v i ≤ surplus balance (run (interleave (step p)) v calls).1 i := by
  induction calls generalizing v with
  | nil => exact le_rfl
  | cons a tail ih =>
    have credited : surplus balance v i ≤ surplus balance (credit v a.1) i := by
      rw [creditSurplus]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact credited.trans (((surplusStep (conservation p) (credit v a.1) a.2 i).1).trans (ih _))
end
end Rounding.Liquidity
