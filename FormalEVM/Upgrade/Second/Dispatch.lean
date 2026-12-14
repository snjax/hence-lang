import FormalEVM.Upgrade.Second.Paths
import FormalEVM.Upgrade.History

namespace FormalEVM.Upgrade.Second
open EVM World.Examples.Quota
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

/-- In V2 both admin methods always revert, even for the admin. Their selectors
    can share the unknown-selector branch, including malformed calls. -/
def dispatch (i : Input) : Route :=
  if 269060821 = read 4 i.data then
    if arg i 0 < 2^160 ∧ i.value = 0 ∧ 36 ≤ i.data.length then .ok .available else .invalid 83
  else if 1212101035 = read 4 i.data then
    if i.value = 0 ∧ 36 ≤ i.data.length then .ok .consume else .invalid 83
  else .invalid 68


theorem dispatch_iff (m : Method) (i : Input) :
    dispatch i = .ok m ↔ Matches m i ∧ (m = .available ∨ m = .consume) := by
  rw [← Upgrade.dispatch_iff]
  cases m <;> simp [dispatch,Upgrade.dispatch] <;> grind

def Located (i : Input) (e : Storage.Env) (s : Storage.State) : Route → Prop
  | .ok .available => Storage.Plain code i e {} s 83 ⟨78,[arg i 0],[]⟩ s
  | .ok .consume => Storage.Plain code i e {} s 83 ⟨35,[],[]⟩ s
  | .ok _ => False
  | .invalid fee => ∃ stk : List Nat, stk.length ≤ 2 ∧
      Storage.Plain code i e {} s fee ⟨reject,stk,[]⟩ s

theorem locate (i : Input) (e : Storage.Env) (s : Storage.State) :
    Located i e s (dispatch i) := by
  have r := Storage.join (Paths.common i e s) (Paths.routeRead _ _ _ _)
  rw [List.drop_zero,selector,show read 4 (code.drop 13) = 269060821 by decide +kernel] at r
  unfold dispatch
  split
  next ok =>
    rw [ite_eq_left ok] at r
    have t := Storage.join r (Paths.readEntry _ _ _ _ _)
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt,
      Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff,show ¬(2:Nat)^160 = 0 by decide,
      false_or,show read 32 (i.data.drop 4) = arg i 0 from rfl] at t
    split
    next yes => rw [ite_eq_left yes] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[arg i 0],by simp,t⟩
  rename_i bad
  rw [ite_eq_right bad] at r
  have v := Storage.join r (Paths.routeSpend _ _ _ _ _)
  rw [show read 4 (code.drop 23) = 1212101035 by decide +kernel] at v
  simp only [Proof.xor_zero] at v
  split
  next ok =>
    rw [ite_eq_left ok] at v
    have t := Storage.join v (Paths.spendEntry _ _ _ _ _)
    simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at t
    split
    next yes => rw [ite_eq_left yes] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[],by decide,t⟩
  rename_i bad
  rw [ite_eq_right bad] at v
  exact ⟨[read 4 i.data,i.value ||| flag (i.data.length < 36)],by simp,v⟩

variable {i : Input} {e : Storage.Env} {st t : Storage.State}
  {fee : Nat} {stk : List Nat}

theorem rejected (small : stk.length ≤ 2)
    (p : Storage.Plain code i e {} st fee ⟨reject,stk,[]⟩ t) (gas : Nat) :
    Storage.run code i e gas st =
      if gas < fee+5 then (.exception,st) else (.done true [] (gas-(fee+5)),st) := by
  have r : Storage.Plain code i e ⟨reject,stk,[]⟩ t 5 ⟨99,0::0::stk,[]⟩ t := by
    refine Storage.first (g := 1) (b := ⟨97,stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨98,0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨99,0::0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    exact .refl _ _
  exact Storage.stop (r := true) (data := []) (Storage.join p r) rfl gas

theorem inactive (bad : ¬Matches .consume i ∧ ¬Matches .available i)
    (e : Storage.Env) (st : Storage.State) :
    ∃ cost, ∀ gas, Storage.run code i e gas st =
      if gas < cost then (.exception,st) else (.done true [] (gas-cost),st) := by
  have run := locate i e st
  cases h : dispatch i with
  | ok m =>
    obtain ⟨hit, rfl | rfl⟩ := (dispatch_iff _ _).mp h
    · exact False.elim (bad.2 hit)
    · exact False.elim (bad.1 hit)
  | invalid _ =>
    rw [h] at run
    obtain ⟨stk,small,p⟩ := run
    exact ⟨_,rejected small p⟩

end FormalEVM.Upgrade.Second
