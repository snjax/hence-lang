import FormalEVM.DSL.Ledger.Core
import FormalEVM.DSL.LP.Issue
import FormalEVM.DSL.Assignments

namespace FormalEVM.DSL.Ledger
open LP

def Scheme.amount (d : Scheme) := d.grant.getD 0

def initial (d : Scheme) (sender : Nat) : State :=
  LP.mint empty sender d.amount

variable {d : Scheme} {sender : Nat} {out : Outcome} {t : State}

theorem initial_valid (ok : d.check = true) (sender : Nat) : Valid (initial d sender) := by
  apply Valid.empty.mint
  simpa [supply,empty,Scheme.amount] using (Scheme.checked ok).2.1

theorem initial_fixed (d : Scheme) (sender : Nat) : d.Fixed (initial d sender) := by
  intro m mem p t eq
  rw [initial,supply_mint]
  simp [supply,empty,Scheme.amount]

def grants (d : Scheme) (sender : Nat) : Assignments :=
  match d.grant with
  | none => []
  | some n => [(.field "units" sender,n),(.scalar "shares",n)]

theorem initial_eq (d : Scheme) (sender : Nat) :
    (grants d sender).apply empty = initial d sender := by
  have mint_eq (n : Nat) : LP.mint empty sender n =
      replace (replace empty (.field "units" sender) n) (.scalar "shares") n := by
    simp only [LP.mint,balance,supply,empty,Nat.zero_add]
    rfl
  rw [initial,mint_eq]
  funext k
  cases h : d.grant <;> simp [grants,h,Assignments.apply,Scheme.amount,replace,empty]

theorem initializes (ok : d.check = true) (who : sender < 2^160) :
    d.contract.initializes sender [] out t ↔
      out = {result := .success 0} ∧ t = initial d sender := by
  have hs : Ty.address.fits sender = true := by simpa [Ty.fits] using who
  have run : d.contract.initializer.execute {sender} [] =
      some {result := .success 0,updates := (grants d sender).writes} := by
    have unfolded : d.contract.initializer.execute {sender} [] =
        some (Frame.close {updates := (grants d sender).writes} d.contract.initializer {sender}) := by
      unfold Contract.initializer Scheme.contract Scheme.initRules grants
      cases d.grant <;> rfl
    rw [unfolded]
    simp only [Frame.close,Assignments.funded]
    rfl
  have inv : d.contract.invariant (initial d sender) :=
    LP.invariant_iff.mpr (initial_valid ok sender).issued
  have nodup : ((grants d sender).map Prod.fst).Nodup := by
    unfold grants
    cases d.grant <;> simp
  simp [Contract.initializes,(Scheme.checked ok).1,hs,run,Plan.realizes,
    Assignments.equivalent _ nodup,initial_eq]
  grind

end FormalEVM.DSL.Ledger
