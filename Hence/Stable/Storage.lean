import Hence.V1.QuoteMath
import Hence.DSL.Examples.StableTotal
import Hence.EVM.Storage

namespace Hence.Stable
open EVM DSL.Examples.Stable

def totalKey := modulus - 1
def supplyWord (n lp : Nat) := n + lp * 2^96

/-- All address keys are observable, including unlisted assets. Fees use
    native units and reserves use normalized units. The supply cell lives
    outside the address range. No other slot is constrained. -/
structure StorageRep (st : Storage.State) (s : DSL.State) : Prop where
  coin (a : Nat) : a < 2^160 →
    st.current a = V1.packedReserves (s (reserve a)) (s (treasury a))
  balance (a : Nat) : a < 2^160 → s (reserve a) < 2^128
  fees (a : Nat) : a < 2^160 → s (treasury a) < 2^128
  issued : st.current totalKey = supplyWord (s (.scalar "shares")) (s (.scalar "provider"))
  shares : s (.scalar "shares") < 2^96
  owner : s (.scalar "provider") < 2^160

theorem unpackUpper {low width : Nat} (high : Nat) (h : low < 2^width) :
    (low + high * 2^width) >>> width = high := by
  rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

theorem unpackSupply {n : Nat} (lp : Nat) (h : n < 2^96) :
    ((supplyWord n lp <<< 160) % modulus) >>> 160 = n := by
  have small := Nat.mul_lt_mul_of_pos_right h (by decide +kernel : 0 < 2^160)
  rw [supplyWord,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_assoc lp,
    show 2^96 * 2^160 = modulus by decide +kernel, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by decide +kernel)]

theorem emptyStorage (st : Storage.State) (empty : ∀ k, st.current k = 0) :
    StorageRep st DSL.empty := by
  constructor <;> simp [empty,DSL.empty,V1.packedReserves,supplyWord]

theorem fresh_iff {st : Storage.State} {s : DSL.State} (rep : StorageRep st s)
    (valid : Valid s) : st.current totalKey = 0 ↔ s = DSL.empty := by
  rw [rep.issued,supplyWord]
  rcases valid.2 with rfl|pos
  · simp [DSL.empty]
  constructor
  · omega
  · intro eq
    rw [eq] at pos
    exact False.elim ((Nat.lt_irrefl _) pos)

end Hence.Stable
