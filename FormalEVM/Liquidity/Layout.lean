import FormalEVM.DSL.Examples.LiquidityMath
import FormalEVM.V1.QuoteMath
import FormalEVM.EVM.Storage
import FormalEVM.DSL.Conservation

namespace FormalEVM.Liquidity
open EVM DSL DSL.Examples.Liquidity
open FormalEVM.V1 (packedReserves)

/-- Slots 0 and 1 are global. The next 2^160 slots use an injective address
    encoding. The remaining slots are disjoint from every LP write. -/
def slotOf (who : Nat) := who + 2

theorem slotWord {a : Nat} (h : a < 2^160) : slotOf a < modulus := by
  unfold slotOf modulus
  omega

theorem key (who : Nat) (h : who < 2^160) : (2 + who) % modulus = slotOf who := by
  rw [Nat.add_comm]
  exact Nat.mod_eq_of_lt (slotWord h)

theorem separate {x y : Nat} : slotOf x = slotOf y ↔ x = y := by simp [slotOf]

structure Represents (st : Storage.State) (s : DSL.State) : Prop where
  reserves : st.current 0 = packedReserves (X s) (Y s)
  issued : st.current 1 = S s
  units : ∀ i, i < 2^160 → st.current (slotOf i) = U s i

variable {st next : Storage.State} {s t : DSL.State} {e : Storage.Env}

theorem blank (h : ∀ k, st.current k = 0) : Represents st empty := by
  constructor <;> simp [h,empty,X,Y,S,U,packedReserves]

theorem Represents.same (r : Represents st s)
    (eq : ∀ i, i < 2^160 + 2 → next.current i = st.current i) : Represents next s where
  reserves := (eq _ (by decide)).trans r.reserves
  issued := (eq _ (by decide)).trans r.issued
  units i hi := (eq _ (Nat.add_lt_add_right hi 2)).trans (r.units i hi)

theorem Represents.reserve (r : Represents st s) (h : S t = S s)
    (b : ∀ who, U t who = U s who) :
    Represents (st.store e 0 (packedReserves (X t) (Y t))) t where
  reserves := Storage.State.store_at ..
  issued := by rw [Storage.State.store_other _ _ (by decide),r.issued,h]
  units i hi := by rw [Storage.State.store_other _ _ (by simp [slotOf]),r.units i hi,b]

theorem Represents.writeUnits (r : Represents st s) (who n : Nat) :
    Represents (st.store e (slotOf who) n) (replace s (.field "units" who) n) where
  reserves := by rw [Storage.State.store_other _ _ (by simp [slotOf])]; exact r.reserves
  issued := by rw [Storage.State.store_other _ _ (by simp [slotOf])]; exact r.issued
  units i hi := by simp [Storage.State.store,separate,r.units i hi,U,replace,eq_comm]

/-- The second load observes the result of the first store. This also covers
    transferring to the same LP without a special case in the machine. -/
def moved (st : Storage.State) (e : Storage.Env) (src dst n : Nat) :=
  let mid := st.store e (slotOf src) (st.current (slotOf src) - n)
  mid.store e (slotOf dst) (mid.current (slotOf dst) + n)

theorem Represents.moved (r : Represents st s) {src dst : Nat}
    (a : src < 2^160) (b : dst < 2^160) (n : Nat) :
    Represents (Liquidity.moved st e src dst n) (move s (.field "units" src) (.field "units" dst) n) := by
  have h := r.writeUnits (e := e) src (U s src - n)
  unfold Liquidity.moved
  rw [r.units src a]
  dsimp only
  rw [h.units dst b]
  exact h.writeUnits dst _

theorem Represents.issue (r : Represents st s) (lp : Nat) (n : Nat)
    (t : DSL.State) (b : ∀ i, U t i = if i = lp then n else U s i) :
    Represents (((st.store e 0 (packedReserves (X t) (Y t))).store e 1 (S t)).store e (slotOf lp) n) t where
  reserves := by simp [Storage.State.store,slotOf]
  issued := by simp [Storage.State.store,slotOf]
  units i hi := by simp [Storage.State.store,slotOf,b,show st.current (i+2) = _ from r.units i hi]

end FormalEVM.Liquidity
