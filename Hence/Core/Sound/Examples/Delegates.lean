import Hence.Core.Sound.Runs

/-! Between two transactions the ether of a contract can only grow, `Pause.keeps`. This speaks about accounts that have the
code of the package. An account that lets such code speak for it (EIP-7702) has other bytes, and its owner sends transactions
and pays for them. A pause in which it loses ether has to stay possible, or else the certificate would assume something false. -/
namespace Hence.Core.Sound.Delegates
open World.Calls Hence.Core.Open

/-- The world `j`, but the account `a` has spent `amount`. -/
def spent (j : World.Execution.State) (a : World.Address) (amount : Nat) : World.Execution.State :=
  {j with ledger := {j.ledger with balance := fun x => if x = a then j.ledger.balance x - amount else j.ledger.balance x}}

/-- Code that begins with 0xef is not the code of a package that counts its ether. -/
theorem other {P : Package} (counts : P.CountsEther) {code : EVM.Bytes} (h : code.head? = some 0xef) : ¬ P.Image code :=
  fun same => counts.2.1 (by
    rw [List.head?_eq_getElem?] at h ⊢
    exact (same.2 0 fun x m => .inl (counts.2.2 x m)).symm.trans h)

/-- This is why no field may stand in the first byte: then an account that begins with 0xef can have the code of the package. -/
theorem engraved {P : Package} {h : Hole} (mem : h ∈ P.holes) (first : h.start = 0) (wide : 0 < h.bytes) (some_ : P.runtime ≠ []) :
    ∃ code, P.Image code ∧ code.head? = some 0xef := by
  obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil some_
  refine ⟨0xef :: bs,⟨by rw [e]; rfl,fun i away => ?_⟩,rfl⟩
  rw [e]
  cases i with
  | zero => rcases away h mem with x | x <;> omega
  | succ i => rfl

/-- The owner of an account that delegates spends ether between two transactions, whatever contracts there are. -/
theorem pays {cs : List Child} {j : World.Execution.State} {a : World.Address} (amount : Nat)
    (delegates : (j.ledger.code a).head? = some 0xef) (ether : supply (spent j a amount).ledger.balance < EVM.modulus)
    (sized : Sized j) (ticks : ∀ C ∈ cs, C.package.Ticks (blockTime j)) : Pause cs j (spent j a amount) where
  code _ _ := rfl
  storage := rfl
  transient := .inl rfl
  ether := ether
  sized := sized
  ticks := ticks
  keeps C _ counts c image := by
    have : c ≠ a := fun e => other counts delegates (e ▸ image)
    exact Nat.le_of_eq (ite_eq_right this).symm

/-- A contract that counts its ether spends none between two transactions. -/
theorem stays {cs : List Child} {j : World.Execution.State} {C : Child} {a : World.Address} {amount : Nat} (mem : C ∈ cs)
    (counts : C.package.CountsEther) (own : C.package.Image (j.ledger.code a)) (some_ : 0 < amount)
    (rich : amount ≤ j.ledger.balance a) : ¬ Pause cs j (spent j a amount) := fun pause => by
  have := pause.keeps C mem counts a own
  change j.ledger.balance a ≤ if a = a then j.ledger.balance a - amount else _ at this
  rw [ite_eq_left rfl] at this
  omega

end Hence.Core.Sound.Delegates
