import rounding.Traces

namespace Rounding.Enclosure
/-- Low 236 bits store the lower bound in Q108.128.
    The next 19 bits store the width in the same units.
    A set top bit designates an opaque overflow handle. -/
def pack (lo width : ℕ) := lo + 2^236 * width
def external (key : ℕ) := 2^255 + key
def unpack (w : ℕ) : Option (ℕ × ℕ) :=
  if w < 2^255 then some (w % 2^236, w / 2^236) else none

theorem inline {lo width : ℕ} (hl : lo < 2^236) (hw : width < 2^19) :
    pack lo width < 2^255 ∧ unpack (pack lo width) = some (lo,width) := by
  have fit : pack lo width < 2^255 := by
    unfold pack
    norm_num at hl hw ⊢
    omega
  rw [unpack, ite_eq_left fit]
  refine ⟨fit, ?_⟩
  unfold pack
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide),
      Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt hl, Nat.zero_add]

theorem extended {key : ℕ} (hk : key < 2^255) :
    external key < 2^256 ∧ unpack (external key) = none := by
  unfold unpack external
  rw [ite_eq_right (by omega : ¬ 2^255 + key < 2^255)]
  norm_num at hk ⊢
  omega

def Represents (lo width : ℕ) (r : ℝ) :=
  lo ≤ r * 2^128 ∧ r * 2^128 ≤ (lo:ℝ) + width

-- Relative to the actual ideal value, even for r = 0.
theorem relative {lo width : ℕ} {r ε : ℝ} (h : Represents lo width r)
    (pos : 0 ≤ ε) (fits : (width : ℝ) ≤ ε * lo) :
    0 ≤ r - (lo : ℝ)/2^128 ∧ r - (lo : ℝ)/2^128 ≤ ε*r := by
  have h' := fits.trans (mul_le_mul_of_nonneg_left h.1 pos)
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).mpr h.1
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    linarith only [h.2,h']

theorem sameFloor {l r h : ℝ} (left : l ≤ r) (right : r ≤ h)
    (agree : ⌊l⌋ = ⌊h⌋) : ⌊r⌋ = ⌊l⌋ :=
  le_antisymm ((Int.floor_mono right).trans_eq agree.symm) (Int.floor_mono left)

-- A very narrow, sound enclosure may still straddle an integer threshold.
theorem ambiguous {ε : ℝ} (pos : 0 < ε) :
    ∃ l h : ℝ, 0 < l ∧ l < h ∧ h-l ≤ ε*l ∧ ⌊l⌋ < ⌊h⌋ := by
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hl : δ ≤ 1/2 := min_le_right _ _
  have ht : δ ≤ ε/2 := min_le_left _ _
  refine ⟨1-δ, 1, by linarith, by linarith, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hl pos.le]
  · rw [Int.floor_one, Int.floor_lt, Int.cast_one]
    linarith

end Rounding.Enclosure
