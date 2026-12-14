import FormalEVM.DSL.LP.State

/- The surrounding exchange is responsible for authorization, pricing and
   the corresponding liquidity and Transfer logs. These lemmas discharge
   the two ledger writes shared by all issuance and redemption paths. -/
namespace FormalEVM.DSL.LP

private def resize (s : State) (owner units shares : Nat) : State :=
  replace (replace s (.field "units" owner) units) (.scalar "shares") shares

def mint (s : State) (owner n : Nat) : State :=
  resize s owner (balance s owner + n) (supply s + n)

def burn (s : State) (owner n : Nat) : State :=
  resize s owner (balance s owner - n) (supply s - n)

variable {s t : State} {owner n : Nat}

@[simp] theorem supply_mint (s : State) (owner n : Nat) :
    supply (mint s owner n) = supply s + n := by simp [supply,mint,resize,replace]

@[simp] theorem supply_burn (s : State) (owner n : Nat) :
    supply (burn s owner n) = supply s - n := by simp [supply,burn,resize,replace]

@[simp] theorem balance_mint (s : State) (owner n a : Nat) :
    balance (mint s owner n) a = if owner = a then balance s owner + n else balance s a := by
  simp [balance,mint,resize,replace]

@[simp] theorem balance_burn (s : State) (owner n a : Nat) :
    balance (burn s owner n) a = if owner = a then balance s owner - n else balance s a := by
  simp [balance,burn,resize,replace]

@[simp] theorem allowance_mint (s : State) (owner n a b : Nat) :
    allowance (mint s owner n) a b = allowance s a b := by simp [allowance,mint,resize,replace]

@[simp] theorem allowance_burn (s : State) (owner n a b : Nat) :
    allowance (burn s owner n) a b = allowance s a b := by simp [allowance,burn,resize,replace]

private theorem valid_resize (h : Valid s) (owner units shares : Nat) (fits : shares < 2^256)
    (conserved : shares + balance s owner = supply s + units) :
    Valid (resize s owner units shares) := by
  have off : ∀ a, owner ≠ a → resize s owner units shares (.field "units" a) =
      s (.field "units" a) := by
    intro a ne
    simp [LP.resize,replace,ne]
  obtain ⟨m,sum,eq⟩ := h.issued.update off
  have same : m = shares := by
    simp [LP.resize,replace] at eq
    unfold balance at conserved
    omega
  subst m
  refine ⟨by simpa [LP.resize,replace,supply] using sum,?_,?_⟩
  · simpa [LP.resize,replace,supply] using fits
  · simpa [LP.resize,replace,allowance] using h.limits

theorem Valid.mint (h : Valid s) (owner : Nat) (fits : supply s + n < 2^256) :
    Valid (mint s owner n) :=
  valid_resize h owner (LP.balance s owner + n) _ fits (by omega)

theorem Valid.burn (h : Valid s) (funded : n ≤ LP.balance s owner) :
    Valid (burn s owner n) := by
  have bound : LP.balance s owner ≤ supply s := h.issued.bound owner
  apply valid_resize h owner (LP.balance s owner - n) (supply s - n)
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.fits
  omega

theorem mint_eq (h : Valid s) (fits : supply s + n < 2^256) :
    (Equations [.credit (.field "units" owner) n,.credit (.scalar "shares") n] s t ∧
       contract.invariant t) ↔ t = mint s owner n := by
  constructor
  · rintro ⟨eq,_⟩
    funext k
    by_cases a : Key.field "units" owner = k
    · subst k
      simpa [equation,Equation.holds,mint,resize,replace,Update.target,balance] using eq (.field "units" owner)
    by_cases b : Key.scalar "shares" = k <;>
      simpa [equation,Equation.holds,mint,resize,replace,Update.target,a,b,supply] using eq k
  · rintro rfl
    refine ⟨?_,invariant_iff.mpr (h.mint owner fits).issued⟩
    intro k
    by_cases a : Key.field "units" owner = k
    · subst k
      simp [equation,Equation.holds,mint,resize,replace,Update.target,balance]
    by_cases b : Key.scalar "shares" = k
    · subst k
      simp [equation,Equation.holds,mint,resize,replace,Update.target,supply]
    simp [equation,Equation.holds,mint,resize,replace,Update.target,a,b]

theorem burn_eq (h : Valid s) :
    (Equations [.debit (.field "units" owner) n,.debit (.scalar "shares") n] s t ∧
       contract.invariant t) ↔ n ≤ balance s owner ∧ t = burn s owner n := by
  constructor
  · rintro ⟨eq,_⟩
    have left : n ≤ balance s owner ∧ t (.field "units" owner) + n = balance s owner := by
      simpa [equation,Update.target,Equation.holds,balance] using eq (.field "units" owner)
    have right : n ≤ supply s ∧ t (.scalar "shares") + n = supply s := by
      simpa [equation,Update.target,Equation.holds,supply] using eq (.scalar "shares")
    refine ⟨left.1,?_⟩
    funext k
    by_cases a : Key.field "units" owner = k
    · subst k
      simp [burn,resize,replace]
      omega
    by_cases b : Key.scalar "shares" = k
    · subst k
      simp [burn,resize,replace]
      omega
    simpa [equation,Update.target,Equation.holds,a,b,burn,resize,replace] using eq k
  · rintro ⟨funded,rfl⟩
    have bound : n ≤ supply s := Nat.le_trans funded (h.issued.bound owner)
    refine ⟨?_,invariant_iff.mpr (h.burn funded).issued⟩
    intro k
    by_cases a : Key.field "units" owner = k
    · subst k
      simp [equation,Update.target,Equation.holds,burn,resize,replace,balance] at *
      omega
    by_cases b : Key.scalar "shares" = k
    · subst k
      simp [equation,Update.target,Equation.holds,burn,resize,replace,supply] at *
      omega
    simp [equation,Update.target,Equation.holds,a,b,burn,resize,replace]

end FormalEVM.DSL.LP
