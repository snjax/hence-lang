import FormalEVM.DSL.LP

namespace FormalEVM.DSL.LP

variable {s t : State} {owner spender src dst caller n : Nat}

theorem Valid.empty : Valid DSL.empty :=
  ⟨FieldTotal.zero _,by decide,by intro i j; change 0 < 2^256; decide⟩

@[simp] theorem supply_approve (s : State) (owner spender n : Nat) :
    supply (approve s owner spender n) = supply s := by simp [approve,supply,replace]

@[simp] theorem balance_approve (s : State) (owner spender n a : Nat) :
    balance (approve s owner spender n) a = balance s a := by simp [approve,balance,replace]

@[simp] theorem allowance_approve (s : State) (owner spender n a b : Nat) :
    allowance (approve s owner spender n) a b =
      if owner = a ∧ spender = b then n else allowance s a b := by
  simp [approve,allowance,replace]

@[simp] theorem supply_transfer (s : State) (src dst n : Nat) :
    supply (transfer s src dst n) = supply s := by
  simp [transfer,supply,move,credit,replace]

@[simp] theorem allowance_transfer (s : State) (src dst n a b : Nat) :
    allowance (transfer s src dst n) a b = allowance s a b := by
  simp [transfer,allowance,move,credit,replace]

theorem transfer_self (funded : n ≤ LP.balance s src) : transfer s src src n = s :=
  move_self funded

theorem spend_self (funded : n ≤ LP.balance s src) :
    spend s src src caller n = approve s src caller (allowance s src caller - n) := by
  rw [spend,transfer_self funded]

theorem allowance_spend (s : State) (src dst caller n a b : Nat) :
    allowance (spend s src dst caller n) a b =
      if src = a ∧ caller = b then allowance s src caller - n else allowance s a b := by
  simp [spend]

theorem Valid.approve (h : Valid s) (owner spender : Nat) (fits : n < 2^256) :
    Valid (approve s owner spender n) := by
  refine ⟨?_,by simpa using h.fits,?_⟩
  · simpa [FieldTotal,LP.approve,supply,replace] using h.issued
  · intro a b
    rw [allowance_approve]
    split
    · exact fits
    · exact h.limits a b

theorem Valid.transfer (h : Valid s) (dst : Nat) (funded : n ≤ LP.balance s src) :
    Valid (transfer s src dst n) := by
  refine ⟨?_,by simpa using h.fits,?_⟩
  · rw [supply_transfer]
    exact ((h.issued.transfer_iff (dst := dst)).mpr ⟨funded,rfl⟩).2
  · intro a b
    rw [allowance_transfer]
    exact h.limits a b

theorem Valid.spend (h : Valid s) (dst caller : Nat) (funded : n ≤ LP.balance s src) :
    Valid (spend s src dst caller n) :=
  (h.transfer dst funded).approve src caller
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h.limits src caller))

theorem approve_eq (h : Valid s) (fits : n < 2^256) :
    (Equations [.assign (.relation "limit" owner spender) n] s t ∧ contract.invariant t) ↔
      t = approve s owner spender n := by
  constructor
  · rintro ⟨eq,_⟩
    funext j
    by_cases key : Key.relation "limit" owner spender = j <;>
      simpa [equation,Equation.holds,approve,replace,Update.target,key] using eq j
  · rintro rfl
    refine ⟨?_,invariant_iff.mpr (h.approve owner spender fits).issued⟩
    intro k
    by_cases key : Key.relation "limit" owner spender = k <;>
      simp [equation,Equation.holds,approve,replace,Update.target,key]

theorem transfer_eq (h : Valid s) (funded : n ≤ LP.balance s src) :
    (Equations [.unknown (.field "units" src),.credit (.field "units" dst) n] s t ∧
      contract.invariant t) ↔ t = transfer s src dst n := by
  rw [invariant_iff]
  constructor
  · rintro ⟨eq,post⟩
    have same : supply t = supply s := eq.frame (by simp [Update.target])
    rw [same] at post
    exact (h.issued.transfer_iff.mp ⟨eq,post⟩).2
  · rintro rfl
    rw [supply_transfer]
    exact h.issued.transfer_iff.mpr ⟨funded,rfl⟩

theorem spend_eq (h : Valid s) (funded : n ≤ LP.balance s src)
    (allowed : n ≤ allowance s src caller) :
    (Equations [.unknown (.field "units" src),.credit (.field "units" dst) n,
        .debit (.relation "limit" src caller) n] s t ∧ contract.invariant t) ↔
    t = spend s src dst caller n := by
  let left := allowance s src caller - n
  have substituted :
      Equations [.unknown (.field "units" src),.credit (.field "units" dst) n,
        .debit (.relation "limit" src caller) n] s t ↔
      Equations [.unknown (.field "units" src),.credit (.field "units" dst) n]
        (approve s src caller left) t := by
    apply forall_congr'
    intro k
    by_cases key : Key.relation "limit" src caller = k
    · subst k
      simp [equation,Update.target,Equation.holds,approve,replace,left,allowance] at *
      omega
    · simp [equation,Update.target,key,approve,replace]
  rw [substituted,transfer_eq (h.approve src caller
    (Nat.lt_of_le_of_lt (Nat.sub_le _ n) (h.limits src caller))) (by simpa using funded)]
  suffices transfer (approve s src caller left) src dst n = spend s src dst caller n by rw [this]
  funext k
  by_cases key : Key.relation "limit" src caller = k
  · subst k
    simp [spend,transfer,move,credit,replace,approve,left]
  simp [spend,transfer,move,credit,replace,approve,left,key]

end FormalEVM.DSL.LP
