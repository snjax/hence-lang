import Curve3Pool
import amm.Certificates
namespace Curve3Pool
open Curve3Pool.Field
open Curve (paid quote feeBase fee_le)
set_option maxRecDepth 12000

def adminAmount (g f a u : Nat) := a * (f*g/feeBase) / feeBase / u

theorem exactFees (g f a u : Nat) (hf : f ≤ feeBase) (ha : a ≤ feeBase) (hu : 0 < u) :
    fees g f a u (paid g f u) (adminAmount g f a u) ∧
    get_dy g f u (quote g f u) ∧
    paid g f u ≤ quote g f u ∧ quote g f u ≤ paid g f u + 1 :=
  ⟨⟨hf,ha,floor_correct _ _ hu,floor_correct _ _ hu⟩,
    (Curve.quote_correct g f u hu hf).2.2, Curve.gap g f u hu hf⟩

-- The one normalized unit reserved by get_y is enough to prove a
-- strictly positive remaining balance even after paying the administrator.
theorem solvent {g f a u p admin b : Nat} (h : fees g f a u p admin)
    (budget : g+1 ≤ b*u) : p+admin < b := by
  obtain ⟨hf,ha,⟨hu,user,_⟩,⟨_,adm,_⟩⟩ := h
  have keep := fee_le g f hf
  have left : p*u + f*g/feeBase ≤ g := by omega
  have right := adm.trans (fee_le _ a ha)
  have strict := AMM.Certificate.reserves _ _ _ _ _ left right budget
  rw [← Nat.add_mul] at strict
  exact Nat.lt_of_mul_lt_mul_right (show (p+admin)*u < b*u from strict)

def settled (p : Pool) (i j : Coin) (received out admin : Nat) : Pool
  | .shares => p shares
  | .reserve k =>
    if k = i then p (reserve k) + received
    else if k = j then p (reserve k) - (out+admin)
    else p (reserve k)

theorem ledger (p t : Pool) (i j : Coin) (dx dy admin : Nat) (hne : i ≠ j) :
    Protocol.Equations (exchange i j dx dy admin) p t ↔
    dy+admin ≤ p (reserve j) ∧ t = settled p i j dx dy admin := by
  constructor
  · intro h
    have hj := h (reserve j)
    simp [exchange,Protocol.equation,Protocol.Equation.holds,Ne.symm hne] at hj
    refine ⟨hj.1,?_⟩
    funext k
    have hh := h k
    cases k with
    | shares => simpa [exchange,Protocol.equation,Protocol.Equation.holds,settled] using hh
    | reserve k =>
      by_cases a : k = i
      · subst k
        simpa [exchange,Protocol.equation,Protocol.Equation.holds,settled,hne] using hh
      · by_cases b : k = j
        · subst k
          simp [settled,a]
          omega
        · simpa [exchange,Protocol.equation,Protocol.Equation.holds,settled,a,b] using hh
  · rintro ⟨le,rfl⟩ k
    cases k with
    | shares => simp [settled,exchange,Protocol.equation,Protocol.Equation.holds]
    | reserve k =>
      by_cases a : k = i
      · subst k
        simp [settled,exchange,Protocol.equation,Protocol.Equation.holds,hne]
      · by_cases b : k = j
        · subst k
          simp [settled,exchange,Protocol.equation,Protocol.Equation.holds,a,le,Nat.sub_add_cancel]
        · simp [settled,exchange,Protocol.equation,Protocol.Equation.holds,a,b]

theorem oneSettlement (p : Pool) (i j : Coin) (dx dy admin g f a : Nat) (hne : i ≠ j)
    (h : fees g f a (unit j) dy admin) (budget : g + 1 ≤ normalized p j) :
    ∃! t : Pool, Protocol.Equations (exchange i j dx dy admin) p t ∧
      t shares = p shares ∧ 0 < t (reserve j) := by
  have bound : dy + admin < p (reserve j) := solvent h budget
  refine ⟨settled p i j dx dy admin,
    ⟨(ledger _ _ _ _ _ _ _ hne).mpr ⟨bound.le,rfl⟩,rfl,?_⟩,
    fun t ht => ((ledger _ _ _ _ _ _ _ hne).mp ht.1).2⟩
  simp [settled, Ne.symm hne, bound]

#print axioms exactFees
#print axioms solvent
#print axioms oneSettlement
end Curve3Pool
