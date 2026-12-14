import FormalEVM.Token.Reads
import FormalEVM.DSL.Examples.Allowance

namespace FormalEVM.Token
open EVM
open DSL.Examples.Token (bal limit)

/-- A logical cell paired with the corresponding concrete slot. -/
inductive Cell where
  | balance (owner : Nat)
  | allowance (owner spender : Nat)

namespace Cell

def key : Cell → DSL.Key
  | .balance a => bal a
  | .allowance a b => limit a b

def slot : Cell → Nat
  | .balance a => balanceSlot a
  | .allowance a b => allowanceSlot a b

theorem slot_lt (k : Cell) : k.slot < modulus := by
  cases k <;> exact keccak_lt _

theorem key_inj {a b : Cell} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp_all [key,bal,limit]

def Matches (a : Cell) (st : Storage.State) (s : DSL.State) : Prop :=
  st.current a.slot = s a.key

/-- Only writes along the current path must be separated from the observed
    key, and only when their logical keys differ. -/
def Separate (a b : Cell) : Prop := b.key ≠ a.key → a.slot ≠ b.slot

variable {a b : Cell} {st : Storage.State} {s : DSL.State}

theorem Matches.touch (h : a.Matches st s) (k : Nat) : a.Matches (st.touch k) s := h

theorem Matches.store (h : a.Matches st s) (e : Storage.Env) (v : Nat)
    (sep : a.Separate b) :
    a.Matches (st.store e b.slot v) (DSL.replace s b.key v) := by
  unfold Matches DSL.replace
  by_cases eq : b.key = a.key
  · rw [ite_eq_left eq, key_inj eq, Storage.State.store_at]
  · rw [ite_eq_right eq, Storage.State.store_other _ _ (sep eq)]
    exact h

theorem store_target (st : Storage.State) (e : Storage.Env) (s : DSL.State)
    (b : Cell) (v : Nat) :
    b.Matches (st.store e b.slot v) (DSL.replace s b.key v) := by
  simp [Matches,DSL.replace]

theorem Matches.approve (h : a.Matches st s) (e : Storage.Env) (v : Nat)
    {owner spender : Nat} (sep : a.Separate (.allowance owner spender)) :
    a.Matches (st.store e (allowanceSlot owner spender) v)
      (DSL.replace s (limit owner spender) v) :=
  by simpa only [slot,key] using h.store e v sep

/-- The two SSTORE arguments include the real SUB and ADD reductions.
    The recipient is read from the intermediate storage. -/
def moveWords (st : Storage.State) (e : Storage.Env) (src dst n : Nat) : Storage.State :=
  let debit := (st.current (balanceSlot src) + modulus - n) % modulus
  let mid := st.store e (balanceSlot src) debit
  mid.store e (balanceSlot dst) ((mid.current (balanceSlot dst) + n) % modulus)

/-- The invariant before and after the transfer bounds both stored words.
    In particular, the addition cannot wrap even if the addresses alias. -/
theorem Matches.move (h : a.Matches st s) (e : Storage.Env) {src dst n : Nat}
    (pre : DSL.Examples.Token.invariant s) (funds : n ≤ s (bal src))
    (source : st.current (balanceSlot src) = s (bal src))
    (dest : (balance dst).Matches st s) (pair : (balance dst).Separate (balance src))
    (sepSrc : a.Separate (balance src)) (sepDst : a.Separate (balance dst)) :
    a.Matches (moveWords st e src dst n) (DSL.move s (bal src) (bal dst) n) := by
  let left := s (bal src) - n
  let mid := DSL.replace s (bal src) left
  let mid' := st.store e (balanceSlot src) left
  have total := DSL.Examples.Token.invariant_iff.mp pre
  have lt : left < modulus :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (total.bound src)) (by decide)
  have debit : (st.current (balanceSlot src) + modulus - n) % modulus = left := by
    rw [source, Nat.add_comm, Nat.add_sub_assoc funds, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt lt
  have atDst : mid'.current (balanceSlot dst) = mid (bal dst) := by
    simpa only [Matches,slot,key,mid,mid'] using dest.store e left pair
  have post := (total.transfer_iff (src := src) (dst := dst) (n := n)).mpr ⟨funds,rfl⟩
  have bound : DSL.move s (bal src) (bal dst) n (bal dst) < modulus :=
    Nat.lt_of_le_of_lt (post.2.bound dst) (by decide)
  have fit : mid (bal dst) + n < modulus := by
    simpa only [DSL.move,DSL.credit,DSL.replace,ite_true,mid,left] using bound
  unfold moveWords
  rw [debit]
  change a.Matches (mid'.store e (balanceSlot dst) ((mid'.current (balanceSlot dst) + n) % modulus)) _
  rw [atDst, Nat.mod_eq_of_lt fit]
  simpa only [slot,key,mid',DSL.move,DSL.credit] using
    (h.store e left sepSrc).store e (mid (bal dst) + n) sepDst

theorem Matches.skip (h : a.Matches st s) {src dst n : Nat} (funds : n ≤ s (bal src))
    (skip : n = 0 ∨ src = dst) :
    a.Matches st (DSL.move s (bal src) (bal dst) n) := by
  rcases skip with rfl | rfl
  · have zero (t : DSL.State) (k : DSL.Key) : DSL.replace t k (t k) = t := by
      funext j
      by_cases eq : k = j <;> simp [DSL.replace, eq]
    simpa only [DSL.move,DSL.credit,Nat.sub_zero,Nat.add_zero,zero] using h
  · rw [DSL.move_self funds]
    exact h

end Cell
end FormalEVM.Token
