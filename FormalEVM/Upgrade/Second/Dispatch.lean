import FormalEVM.Upgrade.Second.Paths
import FormalEVM.Upgrade.History

namespace FormalEVM.Upgrade.Second
open EVM World.Examples.Quota
set_option maxRecDepth 5000

/-- In V2 both admin methods always revert, even for the admin. Their selectors
    can share the unknown-selector branch, including malformed calls. -/
def dispatch (i : Input) : Route :=
  if 4 ≤ i.data.length ∧ i.value = 0 then
    if 269060821 = read 4 i.data then
      if arg i 0 < 2^160 ∧ 36 ≤ i.data.length then .ok .available else .invalid 98
    else if 1212101035 = read 4 i.data then
      if i.data.length < 36 then .invalid 105 else .ok .consume
    else .invalid 81
  else .invalid 26

theorem dispatch_iff (m : Method) (i : Input) :
    dispatch i = .ok m ↔ Matches m i ∧ (m = .available ∨ m = .consume) := by
  rw [← Upgrade.dispatch_iff]
  cases m <;> simp [dispatch,Upgrade.dispatch] <;> grind

def Located (i : Input) (e : Storage.Env) (s : Storage.State) : Route → Prop
  | .ok .available => Storage.Plain code i e {} s 98 ⟨54,[],[]⟩ s
  | .ok .consume => Storage.Plain code i e {} s 105 ⟨86,[],[]⟩ s
  | .ok _ => False
  | .invalid fee => ∃ stk : List Nat, stk.length ≤ 2 ∧
      Storage.Plain code i e {} s fee ⟨reject,stk,[]⟩ s

theorem locate (i : Input) (e : Storage.Env) (s : Storage.State) :
    Located i e s (dispatch i) := by
  have p := Paths.nonpayable i e s
  simp only [Nat.or_eq_zero_iff,Proof.flag_zero,Nat.not_lt] at p
  unfold dispatch
  split
  case isFalse bad => rw [ite_eq_right bad] at p; exact ⟨[],by decide,p⟩
  rename_i ok
  rw [ite_eq_left ok] at p
  have r := Storage.join p (Paths.routeRead i e s)
  rw [List.drop_zero,selector,show read 4 (code.drop 16) = 269060821 by decide +kernel] at r
  split
  next ok =>
    rw [ite_eq_left ok] at r
    have t := Storage.join r (Paths.readEntry _ _ _ _)
    have chk : ((read 32 (i.data.drop 4) >>> 160) ||| flag (i.data.length < 36)) = 0 ↔
        arg i 0 < 2^160 ∧ 36 ≤ i.data.length := by
      simp [arg, Nat.or_eq_zero_iff, Proof.flag_zero,
        Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
    simp only [chk] at t
    split
    next ok => rw [ite_eq_left ok] at t; exact t
    next bad => rw [ite_eq_right bad] at t; exact ⟨[],by decide,t⟩
  rename_i bad
  rw [ite_eq_right bad] at r
  have v := Storage.join r (Paths.routeSpend i e s _)
  rw [show read 4 (code.drop 26) = 1212101035 by decide +kernel] at v
  split
  next ok =>
    rw [ite_eq_left ok] at v
    have t := Storage.join v (Paths.spendEntry _ _ _ _)
    split
    next bad => rw [ite_eq_left bad] at t; exact ⟨[],by decide,t⟩
    next ok => rw [ite_eq_right ok] at t; exact t
  next bad => rw [ite_eq_right bad] at v; exact ⟨[read 4 i.data],by simp,v⟩

variable {i : Input} {e : Storage.Env} {st t : Storage.State}
  {fee : Nat} {stk : List Nat}

theorem rejected (small : stk.length ≤ 2)
    (p : Storage.Plain code i e {} st fee ⟨reject,stk,[]⟩ t) (gas : Nat) :
    Storage.run code i e gas st =
      if gas < fee+5 then (.exception,st) else (.done true [] (gas-(fee+5)),st) := by
  have r : Storage.Plain code i e ⟨reject,stk,[]⟩ t 5 ⟨37,0::0::stk,[]⟩ t := by
    refine Storage.first (g := 1) (b := ⟨35,stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨36,0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
    refine Storage.first (g := 2) (b := ⟨37,0::0::stk,[]⟩) (t := t) rfl (by simp; omega) ?_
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
