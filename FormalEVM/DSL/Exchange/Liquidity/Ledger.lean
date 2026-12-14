import FormalEVM.DSL.LP.Issue
import FormalEVM.DSL.Exchange.State

namespace FormalEVM.DSL.Exchange

variable {s t : State} {a : Ambient} {owner n : Nat}

theorem Valid.mint (h : Valid s) (owner : Nat) (fits : LP.supply s + n < 2^256) :
    Valid (LP.mint s owner n) :=
  ⟨h.lp.mint owner fits,h.metadata.factory,h.metadata.token,h.metadata.self,
    h.metadata.name,h.metadata.symbol,h.metadata.decimals⟩

theorem Valid.burn (h : Valid s) (funded : n ≤ LP.balance s owner) :
    Valid (LP.burn s owner n) :=
  ⟨h.lp.burn funded,h.metadata.factory,h.metadata.token,h.metadata.self,
    h.metadata.name,h.metadata.symbol,h.metadata.decimals⟩

namespace Full.Liquidity

def issuance (initial : Bool) (owner n : Nat) : List Update :=
  if initial then [.assign (.scalar "shares") n,.assign (.field "units" owner) n]
  else [.credit (.field "units" owner) n,.credit (.scalar "shares") n]

def redemption (owner n : Nat) : List Update :=
  [.debit (.field "units" owner) n,.debit (.scalar "shares") n]

/-- A fresh issuance writes both coordinates by assignment. This is equivalent
    to minting only because the total determines every balance at zero. -/
theorem initial_iff (h : Valid s) (z : LP.supply s = 0) :
    Equations (issuance true owner n) s t ↔ Equations (issuance false owner n) s t := by
  have unowned : LP.balance s owner = 0 := Nat.eq_zero_of_le_zero (z ▸ h.lp.issued.bound owner)
  unfold LP.supply at z
  unfold LP.balance at unowned
  apply forall_congr'
  intro k
  by_cases x : Key.scalar "shares" = k
  · subst k
    simp [equation,Equation.holds,Update.target,issuance,z]
  by_cases y : Key.field "units" owner = k
  · subst k
    simp [equation,Equation.holds,Update.target,issuance,unowned]
  simp [equation,Equation.holds,Update.target,issuance,x,y]

private theorem inject_resize (owner units shares : Nat) :
    a.inject (replace (replace s (.field "units" owner) units) (.scalar "shares") shares) =
      replace (replace (a.inject s) (.field "units" owner) units) (.scalar "shares") shares := by
  funext k
  cases k <;> simp [Ambient.inject,replace]
  grind

theorem inject_mint (a : Ambient) (s : State) (owner n : Nat) :
    a.inject (LP.mint s owner n) = LP.mint (a.inject s) owner n :=
  inject_resize owner (LP.balance s owner + n) (LP.supply s + n)

theorem inject_burn (a : Ambient) (s : State) (owner n : Nat) :
    a.inject (LP.burn s owner n) = LP.burn (a.inject s) owner n :=
  inject_resize owner (LP.balance s owner - n) (LP.supply s - n)

theorem issue_iff (h : Valid s) (pre : Ambient.Clean s) (ok : a.Valid)
    {initial : Bool} (fresh : initial → LP.supply s = 0) (fits : LP.supply s + n < 2^256) :
    (Ambient.Clean t ∧ Equations (issuance initial owner n) (a.inject s) (a.inject t) ∧
      contract.invariant (a.inject t)) ↔ t = LP.mint s owner n := by
  have post : Ambient.Clean (LP.mint s owner n) :=
    ⟨pre.address,pre.balance,pre.timestamp,pre.payment⟩
  have replaceInitial : Equations (issuance initial owner n) (a.inject s) (a.inject t) ↔
      Equations (issuance false owner n) (a.inject s) (a.inject t) := by
    cases initial
    · rfl
    · exact initial_iff (h.inject ok) (fresh rfl)
  have issued : (Equations (issuance false owner n) (a.inject s) (a.inject t) ∧
      LP.contract.invariant (a.inject t)) ↔ a.inject t = a.inject (LP.mint s owner n) := by
    rw [inject_mint]
    exact LP.mint_eq (h.inject ok).lp fits
  rw [replaceInitial,invariant_iff,← and_assoc]
  constructor
  · rintro ⟨⟨clean,eq⟩,lp,_⟩
    exact (Ambient.inject_eq clean post).mp (issued.mp ⟨eq,lp⟩)
  · rintro rfl
    have pair := issued.mpr rfl
    exact ⟨⟨post,pair.1⟩,pair.2,((h.mint owner fits).inject ok).metadata⟩

theorem redeem_iff (h : Valid s) (pre : Ambient.Clean s) (ok : a.Valid)
    (funded : n ≤ LP.balance s owner) :
    (Ambient.Clean t ∧ Equations (redemption owner n) (a.inject s) (a.inject t) ∧
      contract.invariant (a.inject t)) ↔ t = LP.burn s owner n := by
  have post : Ambient.Clean (LP.burn s owner n) :=
    ⟨pre.address,pre.balance,pre.timestamp,pre.payment⟩
  have burned : (Equations (redemption owner n) (a.inject s) (a.inject t) ∧
      LP.contract.invariant (a.inject t)) ↔ a.inject t = a.inject (LP.burn s owner n) := by
    rw [inject_burn]
    exact (LP.burn_eq (h.inject ok).lp).trans (and_iff_right funded)
  rw [invariant_iff]
  constructor
  · rintro ⟨clean,eq,lp,_⟩
    exact (Ambient.inject_eq clean post).mp (burned.mp ⟨eq,lp⟩)
  · rintro rfl
    have pair := burned.mpr rfl
    exact ⟨post,pair.1,pair.2,((h.burn funded).inject ok).metadata⟩

end Full.Liquidity
end FormalEVM.DSL.Exchange
