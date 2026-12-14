import FormalEVM.DSL.Ledger.Journal
import FormalEVM.DSL.Ledger.Genesis

namespace FormalEVM.DSL.Ledger.Journal
open LP

/-- A sequence of admitted calls. No inductive invariant, method-specific
    postcondition or precomputed transition function is supplied by the user. -/
inductive Series (d : Scheme) : State → List Effect → State → Prop where
  | nil {s} : Series d s [] s
  | step {s t u : State} {caller x y z : Nat} {m : Entry} {static : Bool}
      {out : Outcome} {tail : List Effect}
      (mem : m ∈ d.rows) (who : caller < 2^160) (clean : m.op.Clean x y)
      (second : y < 2^256) (third : z < 2^256)
      (call : d.contract.admits m.name
        {sender := caller,args := m.op.arguments x y z,read := s,static} [] out t)
      (rest : Series d t tail u) : Series d s (out.trace ++ tail) u

variable {d : Scheme} {s t : State} {events : List Effect} {caller x y z : Nat}
  {static : Bool} {m : Entry}

private theorem effect_valid (v : Valid s) (second : y < 2^256) (op : Op)
    (safe : op.fits d.amount = true) :
    Valid (op.effect s caller x y z static).2 := by
  cases op <;> try exact v
  case send =>
    simp only [Op.effect,sendResult]
    split
    · exact v
    split
    · exact v
    exact v.transfer _ (by omega)
  case approve =>
    simp only [Op.effect,approveResult]
    split
    · exact v
    exact v.approve _ _ second
  case spend =>
    simp only [Op.effect,spendResult]
    split
    · exact v
    split
    · exact v
    split
    · exact v
    exact v.spend _ _ (by omega)
  case split f =>
    simp only [Op.effect,Distribute.effect]
    split
    · exact v
    split
    · exact v
    exact Distribute.valid v (by omega) (Portion.bound safe _)

theorem Series.explains (calls : Series d s events t) (ok : d.check = true)
    (valid : Valid s) (fixed : d.Fixed s) :
    Valid t ∧ d.Fixed t ∧ Explains s events t := by
  induction calls with
  | nil => exact ⟨valid,fixed,empty _⟩
  | @step s t u caller x y z m static out tail mem who clean second third call _ ih =>
    have law := Journal.explains ok mem valid fixed who clean second third call
    have next : Valid t := by
      have h := (admits_iff ok mem valid fixed who clean second third).mp call
      change Valid (out,t).2
      rw [h]
      split
      · exact effect_valid (d := d) valid second m.op ((Scheme.checked ok).2.2 m mem).1
      exact valid
    have same : d.Fixed t := fun e row eq => law.supply.trans (fixed e row eq)
    obtain ⟨v,f,journal⟩ := ih next same
    exact ⟨v,f,law.append journal⟩

theorem Series.fromGenesis {raw : List Nat} {creator : Nat} {out : Outcome}
    (calls : Series d s events t) (src : Translation raw d) (who : creator < 2^160)
    (start : d.contract.initializes creator [] out s) :
    Valid t ∧ supply t = d.amount ∧ (∀ item ∈ events, Standard item) ∧
    ∀ a, balance t a + (events.map (sentBy a)).sum =
      (if creator = a then d.amount else 0) + (events.map (receivedBy a)).sum := by
  obtain ⟨_,rfl⟩ := (initializes src.checked who).mp start
  obtain ⟨valid,_,law⟩ := calls.explains src.checked (initial_valid src.checked _) (initial_fixed _ _)
  refine ⟨valid,?_,law.standard,?_⟩
  · rw [law.supply,initial,supply_mint]
    simp [supply,DSL.empty]
  · intro a
    rw [law.balance,initial,balance_mint]
    simp [balance,DSL.empty]

end FormalEVM.DSL.Ledger.Journal
