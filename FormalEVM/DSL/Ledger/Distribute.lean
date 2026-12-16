import FormalEVM.DSL.Ledger.Core

/- The same analysis covers three distinct accounts and every aliasing pattern.
   A write changes the field total by exactly its own signed delta. -/
namespace FormalEVM.DSL.Ledger.Distribute
open LP

def debit (s : State) (a n : Nat) := replace s (.field "units" a) (balance s a - n)
def give (s : State) (a n : Nat) := credit s (.field "units" a) n

def settled (s : State) (src a b n cut : Nat) :=
  give (give (debit s src n) a (n-cut)) b cut

def writes (src a b n cut : Nat) : List Update :=
  [.debit (.field "units" src) n, .credit (.field "units" a) (n-cut),
    .credit (.field "units" b) cut]

def success (src a b n cut : Nat) : Outcome :=
  ⟨.success 1,[.log "Transfer" [src,a,n-cut],.log "Transfer" [src,b,cut]]⟩

def effect (s : State) (src a b n : Nat) (static : Bool) (f : Portion) : Outcome × State :=
  if n > balance s src then failed .empty s
  else if static then failed .staticViolation s
  else (success src a b n (f.value n),settled s src a b n (f.value n))

variable {s t : State} {src a b n cut m : Nat}

@[simp] theorem supply_settled : supply (settled s src a b n cut) = supply s := by
  simp [supply,settled,give,credit,debit,replace]

theorem debited (v : Valid s) (h : n ≤ balance s src) :
    FieldTotal (debit s src n) "units" (supply s - n) := by
  obtain ⟨k,total,eq⟩ := FieldTotal.update (owner := src) (b := debit s src n) v.issued
    (by intro i ne; simp [debit,replace,ne])
  simp [debit,replace,balance] at eq h
  rw [show supply s - n = k by omega]
  exact total

theorem given (h : FieldTotal s "units" m) (a n : Nat) :
    FieldTotal (give s a n) "units" (m+n) := by
  obtain ⟨k,total,eq⟩ := FieldTotal.update (owner := a) (b := give s a n) h
    (by intro i ne; simp [give,credit,replace,ne])
  simp [give,credit,replace] at eq
  rw [show m+n = k by omega]
  exact total

theorem first (v : Valid s) (h : n ≤ balance s src) (small : cut ≤ n) (a : Nat) :
    FieldTotal (give (debit s src n) a (n-cut)) "units" (supply s - cut) := by
  have bound : balance s src ≤ supply s := v.issued.bound src
  rw [show supply s - cut = supply s - n + (n-cut) by omega]
  exact given (debited v h) a _

theorem valid (v : Valid s) (h : n ≤ balance s src) (small : cut ≤ n) :
    Valid (settled s src a b n cut) := by
  have bound : balance s src ≤ supply s := v.issued.bound src
  refine ⟨?_,by rw [supply_settled]; exact v.fits,?_⟩
  · rw [supply_settled]
    have p := given (first v h small a) b cut
    rwa [Nat.sub_add_cancel (by omega)] at p
  · intro x y
    simpa [allowance,settled,give,credit,debit,replace] using v.limits x y

private theorem satisfied (h : n ≤ balance s src) :
    Equations (writes src a b n cut) s (settled s src a b n cut) := by
  intro k
  unfold balance at h
  by_cases r : Key.field "units" src = k <;>
    by_cases x : Key.field "units" a = k <;>
    by_cases y : Key.field "units" b = k <;>
    simp [writes,settled,give,credit,replace,debit,balance,equation,Equation.holds,
      Update.target,r,x,y] at * <;> grind

theorem covered (h : n ≤ balance s src) :
    underfunded s (writes src a b n cut) = false := by
  have eq := satisfied (a := a) (b := b) (cut := cut) h
  rw [underfunded,List.any_eq_false]
  intro u mem
  have spec := eq u.target
  have resolved := no_unknown (k := u.target) (writes := writes src a b n cut) (by simp [writes])
  generalize equation u.target (writes src a b n cut) = e at spec resolved ⊢
  unfold Equation.holds at spec
  unfold Equation.underfunded
  split at spec <;> simp_all

theorem equations (v : Valid s) (h : n ≤ balance s src) (small : cut ≤ n) :
    (Equations (writes src a b n cut) s t ∧ contract.invariant t) ↔
      t = settled s src a b n cut := by
  constructor
  · intro p
    exact funext fun k => p.1.agree (satisfied h) (by simp [writes])
  · rintro rfl
    exact ⟨satisfied h, invariant_iff.mpr (valid v h small).issued⟩

end FormalEVM.DSL.Ledger.Distribute
