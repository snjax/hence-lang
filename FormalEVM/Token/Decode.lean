import FormalEVM.Token.AddressPaths
import FormalEVM.EVM.Storage

namespace FormalEVM.Token
open EVM

theorem decoded {m : Method} {i : Input} (ok : Decodes m i) :
    Path code i {} (fee m + addressCost m) ⟨resume m,stack m i,memory m i⟩ := by
  have p := addressPaths m i
  unfold AddressPath at p
  rw [ite_eq_left ((clean m i).mpr ok.2)] at p
  exact (dispatched ok.1).trans p

theorem badAddress {m : Method} {i : Input} (ok : Accepts m i)
    (no : ¬ Decodes m i) (gas : Nat) :
    run code i gas = (Bill.mk (fee m + addressCost m + 5) true []).settle gas := by
  have p := addressPaths m i
  unfold AddressPath at p
  have bad : dirty m i ≠ 0 := fun h => no ⟨ok,(clean m i).mp h⟩
  rw [ite_eq_right bad] at p
  exact rejectAt ((dispatched ok).trans p) (by cases m <;> simp [stack]) gas

/-- Includes invalid selector, value, length or ABI address padding. The
    decoder accepts trailing data like Solidity. Every finite gas limit is
    covered, including a failure before the rejection block can be reached. -/
theorem malformed (i : Input) (no : ∀ m, ¬ Decodes m i) :
    ∃ cost, ∀ (e : Storage.Env) (s : Storage.State) gas, Storage.run code i e gas s =
      ((Bill.mk cost true []).settle gas, s) := by
  have lift : ∀ cost, (∀ gas, run code i gas = (Bill.mk cost true []).settle gas) →
      ∀ e s gas, Storage.run code i e gas s = ((Bill.mk cost true []).settle gas,s) := by
    intro cost h e s gas
    rw [Storage.run_ofPure,h]
    rw [h,Bill.settle]
    split <;> nofun
  by_cases h : ∃ m, Accepts m i
  · obtain ⟨m,ok⟩ := h
    exact ⟨_,lift _ (badAddress ok (no m))⟩
  · exact ⟨_,lift _ (rejected i (not_exists.mp h))⟩

end FormalEVM.Token
