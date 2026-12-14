-- Проверяем только округление резерва. Байткод и вызовы EVM здесь не моделируются.
namespace PoolRounding

-- x и число долей s точны. Идеальный резерв y равен s² / x при x > 0.
def k (s : Nat) := s * s

-- Резерв округляется вверх с ошибкой не более δ единиц.
def Allowed (δ x s y : Nat) : Prop :=
  k s ≤ x * y ∧ x * y ≤ k s + x * δ

-- Строгая граница запрещает прибавлять единицу при точном делении.
def Strict (x s y : Nat) : Prop :=
  k s ≤ x * y ∧ x * y < k s + x

def Correct (δ : Nat) (f : Nat → Nat → Nat) : Prop :=
  ∀ x s, 0 < x → Allowed δ x s (f x s)

def ceilReserve (x s : Nat) := (k s + x - 1) / x
def floorPlusOne (x s : Nat) := k s / x + 1

theorem ceilStrict (x s : Nat) (hx : 0 < x) : Strict x s (ceilReserve x s) := by
  have lo := Nat.lt_mul_div_succ (k s + x - 1) hx
  have hi := Nat.mul_div_le (k s + x - 1) x
  rw [Nat.mul_succ] at lo
  unfold Strict ceilReserve
  omega

theorem ceilOne : Correct 1 ceilReserve := by
  intro x s hx
  obtain ⟨lo, hi⟩ := ceilStrict x s hx
  exact ⟨lo, by rw [Nat.mul_one]; exact Nat.le_of_lt hi⟩

-- Перенос доказательства при ослаблении допуска для любой реализации.
theorem relax {f : Nat → Nat → Nat} {δ δ' : Nat}
    (h : Correct δ f) (grow : δ ≤ δ') : Correct δ' f := by
  intro x s hx
  obtain ⟨lo, hi⟩ := h x s hx
  exact ⟨lo, Nat.le_trans hi (Nat.add_le_add_left (Nat.mul_le_mul_left x grow) _)⟩

theorem ceilTwo : Correct 2 ceilReserve :=
  relax ceilOne (by decide)

theorem floorPlusOneValid : Correct 1 floorPlusOne := by
  intro x s hx
  have lo := Nat.lt_mul_div_succ (k s) hx
  have hi := Nat.mul_div_le (k s) x
  unfold Allowed floorPlusOne
  rw [Nat.mul_one, Nat.mul_succ]
  rw [Nat.mul_succ] at lo
  omega

-- При x = s = 2 вторая реализация возвращает 3 вместо 2.
theorem floorPlusOneFailsStrict : ¬ Strict 2 2 (floorPlusOne 2 2) := by
  unfold Strict floorPlusOne k
  decide

-- При x = 2 и s = 3 нулевой допуск потребовал бы 2y = 9.
theorem zeroImpossible : ¬ ∃ y, Allowed 0 2 3 y := by
  intro h
  obtain ⟨y, lo, hi⟩ := h
  unfold k at lo hi
  omega

#print axioms ceilStrict
#print axioms ceilOne
#print axioms relax
#print axioms ceilTwo
#print axioms floorPlusOneValid
#print axioms floorPlusOneFailsStrict
#print axioms zeroImpossible

end PoolRounding
