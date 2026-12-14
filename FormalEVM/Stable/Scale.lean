import FormalEVM.Stable.SetupPaths
import FormalEVM.Stable.PriceSpec
import FormalEVM.Stable.RouteEntry

namespace FormalEVM.Stable.Setup
open EVM DSL.Examples.Stable
set_option maxRecDepth 16000
attribute [local irreducible] EVM.read scratch

variable (i : Input) (e : Storage.Env) (s : Storage.State) (m : Bytes)

def target (dx : Nat) (m : Bytes) : Frame :=
  ⟨if dx < cap then 707 else 1084,if dx < cap then [dx] else [],m⟩

private theorem inputWord (i : Input) : read 32 (i.data.drop 4) = arg i 4 := rfl

theorem nativePath : ∃ g, Storage.Plain code i e ⟨693,[],m⟩ s g
    (target (arg i 4) m) s := by
  have h := native i e s m
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff_lt (by decide : 0 < 2^241),inputWord] at h
  change Storage.Plain _ _ _ _ _ _ ⟨if arg i 4 < cap then 704 else 1084,[],m⟩ _ at h
  unfold target
  by_cases small : arg i 4 < cap
  · simp only [ite_eq_left small] at h ⊢
    exact ⟨_,Storage.join h (loadIn i e s m)⟩
  · simp only [ite_eq_right small] at h ⊢
    exact ⟨_,h⟩

private theorem threshold (n : Nat) :
    n > (((modulus - 1 - 0) >>> 15) / (read 5 (code.drop 660))) ↔ cap ≤ n * 10^12 := by
  rw [← scaled_cutoff]
  rw [gt_iff_lt, ←Nat.succ_le_iff]
  exact iff_of_eq (congrArg (· ≤ n) (by decide +kernel))

theorem scaledPath : ∃ g, Storage.Plain code i e ⟨659,[],m⟩ s g
    (target (arg i 4 * 10^12) m) s := by
  have h := cut i e s m
  simp only [threshold,inputWord] at h
  change Storage.Plain _ _ _ _ _ _ ⟨if cap ≤ arg i 4 * 10^12 then 1084 else 679,[],m⟩ _ at h
  unfold target
  by_cases small : arg i 4 * 10^12 < cap
  · rw [ite_eq_right (Nat.not_le.mpr small)] at h
    have tail := scaleIn i e s m
    rw [show read 5 (code.drop 683) = 10^12 by decide +kernel,inputWord] at tail
    rw [Nat.mul_comm (10^12),Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : cap < modulus))] at tail
    simp only [ite_eq_left small]
    exact ⟨_,Storage.join h tail⟩
  · rw [ite_eq_left (Nat.le_of_not_gt small)] at h
    simp only [ite_eq_right small]
    exact ⟨_,h⟩

variable {a b : Nat} (x y z px py : Nat)

theorem outputPath (hb : b < modulus) : ∃ g, Storage.Plain code i e
    ⟨622,[z],scratch [x,y,0,0,a,b,px,py]⟩ s g
    ⟨644,[unit b],scratch [x,y,z,0,a,b,px,py]⟩ s := by
  have h := checkOut i e s z x y a b px py hb
  by_cases single : 30 = b
  · rw [ite_eq_left single] at h
    rw [unit,ite_eq_left single.symm]
    exact ⟨_,h⟩
  · rw [ite_eq_right single] at h
    rw [unit,ite_eq_right (Ne.symm single)]
    have tail := scaleOut i e s (scratch [x,y,z,0,a,b,px,py])
    rw [show read 5 (code.drop 639) = 10^12 by decide +kernel] at tail
    exact ⟨_,Storage.join h tail⟩

theorem scale (ha : a < modulus) (hb : b < modulus) : ∃ g, Storage.Plain code i e
    ⟨622,[z],scratch [x,y,0,0,a,b,px,py]⟩ s g
    (priceStart x y z (arg i 4 * unit a) a b px py (unit b)) s := by
  obtain ⟨_,first⟩ := outputPath (a := a) i e s x y z px py hb
  have h := Storage.join first (checkIn i e s (unit b) x y z a b px py ha)
  let buffer := scratch [x,y,z,0,a,b,px,py,unit b]
  by_cases single : 30 = a
  · rw [ite_eq_left single] at h
    rw [show unit a = 1 from ite_eq_left single.symm,Nat.mul_one]
    obtain ⟨_,tail⟩ := nativePath i e s buffer
    exact ⟨_,Storage.join h tail⟩
  · rw [ite_eq_right single] at h
    rw [show unit a = 10^12 from ite_eq_right (Ne.symm single)]
    obtain ⟨_,tail⟩ := scaledPath i e s buffer
    exact ⟨_,Storage.join h tail⟩

end FormalEVM.Stable.Setup
