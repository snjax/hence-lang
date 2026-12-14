import FormalEVM.Stable.Quote
import FormalEVM.Stable.SwapCommit

namespace FormalEVM.Stable.Trade
open DSL.Examples.Stable DSL.Examples.StableMath
set_option maxRecDepth 12000

def cell (s : DSL.State) (a : Nat) := V1.packedReserves (s (reserve a)) (s (treasury a))

def after (d : Route) (s : DSL.State) (n v : Nat) := post d s n (d.y s - v)

def store (e : EVM.Storage.Env) (st : EVM.Storage.State) (d : Route) (s : DSL.State) (n v : Nat) :=
  SwapCommit.post e st d.input d.output
    (cell (after d s n v) d.input) (cell (after d s n v) d.output)
    n (Setup.output d s v) (Setup.charge d s v)

variable {d : Route} {s : DSL.State} {t : Books} {n m r v : Nat}
  {st : EVM.Storage.State}

theorem low (valid : Custody s t) (a : Nat) (ha : listed a) :
    s (reserve a) < 2^128 ∧ s (treasury a) < 2^128 := by
  obtain ⟨b,f⟩ := (valid.covered a ha).limits
  unfold reserveMax at b f
  omega

theorem fitsWord (rep : StorageRep st s) (a : Nat) (h : a < 2^160) : cell s a < EVM.modulus := by
  have x := rep.balance a h
  have y := rep.fees a h
  unfold cell V1.packedReserves EVM.modulus
  omega

theorem inputBound (ok : Custody (after d s n v) t) : d.u s n < 2^128 :=
  (x_post d s n (d.y s-v)) ▸ (show d.x (after d s n v) < 2^128 from
    (low ok _ (inputListed d)).1)

theorem storeX (ok : Custody (after d s n v) t) : Setup.storedX d s n = d.u s n := by
  have lim := inputBound ok
  unfold Route.u at lim
  unfold Setup.storedX cap
  rw [ite_eq_left (by omega)]

theorem feeBound (ok : Custody (after d s n v) t) :
    s (treasury d.output) + Setup.charge d s v < 2^128 := by
  have lim := (low ok _ (outputListed d)).2
  simpa [after,post,reserve,treasury,Setup.charge] using lim

theorem paidBound (rep : StorageRep st s) (d : Route) (v : Nat) :
    Setup.output d s v < 2^128 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..)
    (Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..))) (rep.balance _ d.wireOut)

theorem bounds (rep : StorageRep st s) (ok : Custody (after d s n v) t) :
    SwapCommit.Bounds d.input d.output (cell s d.input) (cell s d.output)
      (unit d.output) (Setup.output d s v) (d.u s n) (Setup.charge d s v) := by
  have b := inputBound ok
  have f := feeBound ok
  have p := paidBound rep d v
  have big : 2^128 < EVM.modulus := by decide
  exact ⟨by cases d <;> decide,by cases d <;> decide,fitsWord rep _ d.wireIn,
    fitsWord rep _ d.wireOut,by cases d <;> decide,by omega,by omega,by omega⟩

theorem first (rep : StorageRep st s) (ok : Custody (after d s n v) t) :
    SwapCommit.firstWord (cell s d.input) (d.u s n) = cell (after d s n v) d.input := by
  unfold cell
  rw [SwapCommit.firstWord_eq (rep.balance _ d.wireIn) (rep.fees _ d.wireIn) (inputBound ok)]
  simp [after,post,reserve,treasury,d.separate.symm]

theorem second (rep : StorageRep st s) (ok : Custody (after d s n v) t) (q : Priced d s n m r v) :
    SwapCommit.secondWord (cell s d.output) (unit d.output) (Setup.output d s v)
      (Setup.charge d s v) = cell (after d s n v) d.output := by
  unfold cell
  rw [SwapCommit.secondWord_eq (rep.balance _ d.wireOut) (feeBound ok) (paidBound rep d v)
    (show (Setup.output d s v + Setup.charge d s v)*unit d.output ≤ s (reserve d.output)
      from q.covered)]
  simp [after,post,reserve,treasury,d.separate,Route.y,Setup.output,Setup.charge,debited]

theorem stored (rep : StorageRep st s) (ok : Custody (after d s n v) t) (e : EVM.Storage.Env) :
    StorageRep (store e st d s n v) (after d s n v) := by
  have kept (a : Nat) (hi : a ≠ d.input) (ho : a ≠ d.output) :
      after d s n v (reserve a) = s (reserve a) ∧
      after d s n v (treasury a) = s (treasury a) := by
    simp [after,post,reserve,treasury,Ne.symm hi,Ne.symm ho]
  have sizes (a : Nat) (ha : a < 2^160) :
      after d s n v (reserve a) < 2^128 ∧ after d s n v (treasury a) < 2^128 := by
    by_cases hi : a = d.input
    · subst a; exact low ok _ (inputListed d)
    by_cases ho : a = d.output
    · subst a; exact low ok _ (outputListed d)
    rw [(kept a hi ho).1,(kept a hi ho).2]
    exact ⟨rep.balance a ha,rep.fees a ha⟩
  refine ⟨?_,fun a ha => (sizes a ha).1,fun a ha => (sizes a ha).2,?_,ok.supply,?_⟩
  · intro a ha
    change (if a = d.output then cell (after d s n v) d.output
      else if a = d.input then cell (after d s n v) d.input else st.current a) = _
    split
    · next eq => subst a; rfl
    next ho =>
      split
      · next eq => subst a; rfl
      next hi => rw [rep.coin a ha,(kept a hi ho).1,(kept a hi ho).2]
  · have hi : totalKey ≠ d.input := by cases d <;> decide
    have ho : totalKey ≠ d.output := by cases d <;> decide
    simp only [store,SwapCommit.post,EVM.Storage.State.store,EVM.Storage.State.touch,
      ite_eq_right hi,ite_eq_right ho,rep.issued,after,scalar_post]
  · rw [after,scalar_post]; exact rep.owner

end FormalEVM.Stable.Trade
