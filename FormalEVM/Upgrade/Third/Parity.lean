import FormalEVM.Upgrade.Third.Dispatch
import FormalEVM.Upgrade.Second.Dispatch

namespace FormalEVM.Upgrade.Third
open EVM
set_option maxRecDepth 6000

variable {i : Input} {e : Storage.Env} {st : Storage.State}

private theorem viewGas
    (p : Storage.Plain code i e {} st 98 ⟨74,[],[]⟩ st)
    (q : Storage.Plain Second.code i e {} st 98 ⟨54,[],[]⟩ st) (gas : Nat) :
    Storage.run code i e gas st = Storage.run Second.code i e gas st := by
  have a := Storage.join p (Paths.readKey _ _ _)
  have b := Storage.join q (Second.Paths.readKey _ _ _)
  have a := Storage.join a (Storage.loadStep rfl (by simp))
  have b := Storage.join b (Storage.loadStep rfl (by simp))
  have a := Storage.join a (Paths.readCounter _ _ _ _ _)
  have b := Storage.join b (Second.Paths.readCounter _ _ _ _ _)
  have a := Storage.join a (Storage.loadStep rfl (by simp))
  have b := Storage.join b (Storage.loadStep rfl (by simp))
  have a := Storage.join a (Paths.readValue _ _ _ _ _)
  have b := Storage.join b (Second.Paths.readValue _ _ _ _ _)
  have stop (t : Storage.State) (n : Nat) :
      Storage.step code i e ⟨96,[0,32],write 32 n⟩ t = .halt 0 false (write 32 n) := by
    apply Storage.step_halt
    change Action.halt (expand (write 32 n) 0 32) false (write 32 n) = _
    rw [expand,write_length]
    rfl
  have old (t : Storage.State) (n : Nat) :
      Storage.step Second.code i e ⟨76,[0,32],write 32 n⟩ t = .halt 0 false (write 32 n) := by
    apply Storage.step_halt
    change Action.halt (expand (write 32 n) 0 32) false (write 32 n) = _
    rw [expand,write_length]
    rfl
  exact (Storage.stop a (stop _ _) gas).trans (Storage.stop b (old _ _) gas).symm

private theorem spendGas
    (p : Storage.Plain code i e {} st 105 ⟨106,[],[]⟩ st)
    (q : Storage.Plain Second.code i e {} st 105 ⟨86,[],[]⟩ st) (gas : Nat) :
    Storage.run code i e gas st = Storage.run Second.code i e gas st := by
  have a := Storage.join p (Paths.spendKey _ _ _)
  have b := Storage.join q (Second.Paths.spendKey _ _ _)
  have a := Storage.join a (Storage.loadStep rfl (by simp))
  have b := Storage.join b (Storage.loadStep rfl (by simp))
  have a := Storage.join a (Paths.spendCounter _ _ _ _ _)
  have b := Storage.join b (Second.Paths.spendCounter _ _ _ _ _)
  have a := Storage.join a (Storage.loadStep rfl (by simp))
  have b := Storage.join b (Storage.loadStep rfl (by simp))
  have a := Storage.join a (Paths.spendFits _ _ _ _ _ _)
  have b := Storage.join b (Second.Paths.spendFits _ _ _ _ _ _)
  split at a
  next insufficient =>
    rw [ite_eq_left insufficient] at b
    exact (rejected (by simp) a gas).trans (Second.rejected (by simp) b gas).symm
  next enough =>
    rw [ite_eq_right enough] at b
    have a := Storage.join a (Paths.spendWrite _ _ _ _ _)
    have b := Storage.join b (Second.Paths.spendWrite _ _ _ _ _)
    cases w : e.static
    · exact (written a rfl rfl w gas).trans (written b rfl rfl w gas).symm
    · exact (noWrite a rfl w gas).trans (noWrite b rfl w gas).symm

/-- Extending the second image costs no additional execution gas on either
    old selector. Includes truncated calldata, value, arbitrary storage,
    static mode, warm/cold reads, writes, refunds and every gas budget. -/
theorem gasParity (i : Input) (selector : read 4 i.data = (header .consume).sig ∨
      read 4 i.data = (header .available).sig)
    (e : Storage.Env) (gas : Nat) (st : Storage.State) :
    Storage.run code i e gas st = Storage.run Second.code i e gas st := by
  have a := locate i e st
  have b := Second.locate i e st
  cases h : Second.dispatch i with
  | ok m =>
    rw [h] at b
    obtain ⟨hit,rfl|rfl⟩ := (Second.dispatch_iff _ _).mp h
    · exact viewGas (located (legacy_iff.mpr hit) trivial e st) b gas
    · exact spendGas (located (legacy_iff.mpr hit) trivial e st) b gas
  | invalid fee =>
    have bad : dispatch i = .invalid fee := by
      rcases selector with left|right
      · simp [header] at left
        simp [dispatch,Second.dispatch,left] at h ⊢
        grind
      · simp [header] at right
        simp [dispatch,Second.dispatch,right] at h ⊢
        grind
    rw [bad] at a
    rw [h] at b
    obtain ⟨_,tiny,p⟩ := a
    obtain ⟨_,small,q⟩ := b
    exact (rejected tiny p gas).trans (Second.rejected small q gas).symm

end FormalEVM.Upgrade.Third
