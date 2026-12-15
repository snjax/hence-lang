import FormalEVM.IR.Auto.Batch.Accounts
import FormalEVM.DSL.Fixed.Transfer
import FormalEVM.DSL.Conservation
import FormalEVM.IR.Auto.UpdateReplay

namespace FormalEVM.IR.Auto.Batch.Accounts
open EVM DSL.Fixed FrameProof

variable {σ : Type} {cols : Columns σ} {a b : σ} {s t : Storage.State}
  {sender to : Nat} {logs : List Storage.Log}

def indexed (funds : Nat → Nat) : DSL.State
  | .field _ owner => funds owner
  | _ => 0

def Sum (supply : Nat) (funds : Nat → Nat) :=
  DSL.FieldTotal (indexed funds) "units" supply ∧ ∀ k, 2^160 ≤ k → funds k = 0

theorem Sum.zero : Sum 0 (fun _ => 0) :=
  ⟨DSL.FieldTotal.zero "units", fun _ _ => rfl⟩

theorem Sum.resize {funds : Nat → Nat} {supply owner amount total : Nat}
    (prev : Sum supply funds) (width : owner < 2^160)
    (equal : total + funds owner = supply + amount) :
    Sum total (fun k => if k = owner then amount else funds k) := by
  obtain ⟨m,h,eq⟩ := DSL.FieldTotal.update (owner := owner)
    (b := indexed fun k => if k = owner then amount else funds k) prev.1
    (fun k ne => by simp [indexed, Ne.symm ne])
  simp only [indexed, ite_true] at eq
  have e : m = total := by omega
  refine ⟨e ▸ h,?_⟩
  intro k hk
  simp only [ite_eq_right (show k ≠ owner by omega)]
  exact prev.2 k hk

def Issued (cols : Columns σ) (a : σ) := Sum (cols.total a) (cols.balance a)


/-- An extra input to write replay, established on every reachable book by
the deployment and history proof. Reads still only need the storage layout. -/
def Funded (cols : Columns σ) (a : σ) (s : Storage.State) :=
  Ready cols a s ∧ Issued cols a

theorem Sum.credit {funds : Nat → Nat} {supply : Nat}
    (h : Sum supply funds) (fits : supply < 2^256) (src : sender < 2^160) (dst n paid : Nat)
    (debit : DSL.Checked.sub (funds sender) n = some paid) :
    (if dst = sender then paid else funds dst) + n < 2^256 := by
  have senderBound : funds sender ≤ supply := h.1.bound sender
  simp only [DSL.Checked.sub] at debit
  split at debit <;> simp at debit
  have mid := h.resize (amount := paid) (total := supply - n) src (by omega)
  have destBound : (if dst = sender then paid else funds dst) ≤ supply - n := mid.1.bound dst
  omega

/-- The full storage and DSL maps are both updated in the same order.
The two slots may be equal. Individual debits are internal to the action. -/
def Movement (cols : Columns σ) (sender to : Nat) (a b : σ) (s t : Storage.State) :=
  cols.total b = cols.total a ∧
  ∃ paid credited,
    t.current = assign (assign s.current (LP.units sender) paid) (LP.units to) credited ∧
    cols.balance b = assign (assign (cols.balance a) sender paid) to credited ∧
    paid < modulus ∧ credited < modulus

def Transfer (cols : Columns σ) (sender to : Nat) (a b : σ) (s t : Storage.State) :=
  cols.limits b = cols.limits a ∧ Movement cols sender to a b s t

theorem Movement.ready (ok : Movement cols sender to a b s t) (rep : Ready cols a s) :
    Ready cols b t := by
  obtain ⟨supply,x,y,slots,funds,hx,hy⟩ := ok
  have apart : ∀ k, 1 ≠ LP.units k := by intro k; unfold LP.units; omega
  refine ⟨?_,?_,supply.symm ▸ rep.fits,?_⟩
  · rw [supply,slots]
    simp only [assign,ite_eq_right (apart _),rep.shares]
  · intro k h
    rw [slots, funds]
    simp [assign, LP.units, show s.current (2+k) = _ from rep.funds k h]
  · intro k h
    rw [funds]
    unfold assign
    split
    · exact hy
    split
    · exact hx
    exact rep.widths _ h

theorem Transfer.ready (ok : Transfer cols sender to a b s t) (rep : Ready cols a s) :
    Ready cols b t := ok.2.ready rep

theorem sameKey (k l : Nat) : LP.units k = LP.units l ↔ k = l := by simp [LP.units]

end FormalEVM.IR.Auto.Batch.Accounts
