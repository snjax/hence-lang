import FormalEVM.World.LocalReceipt
import FormalEVM.World.Gate

namespace FormalEVM.World.Execution.Gate
open Calls

variable {p : Process} {g : Nat} {b : EVM.Frame} {s : EVM.Storage.State}

theorem Linear.storage (path : EVM.Storage.Plain (image p) (Pure.input p.env)
    (context p.journal p.env) p.cpu (project p.journal p.env.owner) g b s) :
    Linear p g (applyStorage p g b s) :=
  ⟨eval_storage path,storage_short path,rfl,rfl⟩

variable {j : State} {f : Frame} {c : Bytes} {d cap : Nat} {rev : Bool} {data : Bytes}

private theorem Installed.receiptAt {cost need : Nat} (gate : Installed c d) (img : j.ledger.code f.codeAt = c)
    (native : precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (h : ∀ gas, EVM.Storage.drive c (Pure.input f) (context j f) (project j f.owner)
      (gas+1) gas ⟨5,[],[]⟩ (project j f.owner) =
      if gas < need then (.exception,project j f.owner) else (.done rev data (gas-cost),s)) :
    run j f = some (if f.gas < 115+need then ⟨j,.exception,0,[]⟩
      else ⟨patch j f.owner s,if rev then .reverted data else .returned data,f.gas-(115+cost),[]⟩) := by
  subst c
  rw [gate.run_open native free]
  by_cases low : f.gas < 115
  · rw [ite_eq_left low,ite_eq_left (show f.gas < 115+need by omega)]
  rw [ite_eq_right low]
  have path := h (f.gas - 115)
  split at path
  next short =>
    rw [ite_eq_left (show f.gas < 115+need by omega)]
    exact (eval_storage_at (j := j) (f := f) path (by simp)).trans
      (by simp [observe,Pure.observed])
  next enough =>
    rw [ite_eq_right (show ¬ f.gas < 115+need by omega)]
    exact (eval_storage_at (j := j) (f := f) path (by simp)).trans
      (by simp [observe,Pure.observed,Nat.sub_sub])

/-- A single cost and stipend threshold for every budget of the same frame. -/
def Tariff (j : State) (f : Frame) (cap : Nat) (rev : Bool)
    (data : Bytes) (s : EVM.Storage.State) : Prop :=
  ∃ cost need, cost ≤ need ∧ need ≤ cap ∧ ∀ gas,
    run j {f with gas} = some (if gas < need then ⟨j,.exception,0,[]⟩
      else ⟨patch j f.owner s,if rev then .reverted data else .returned data,gas-cost,[]⟩)

theorem Tariff.current (h : Tariff j f cap rev data s) : LocalReceipt j f cap rev data s := by
  obtain ⟨cost,need,price,bound,all⟩ := h
  exact ⟨cost,need,price,bound,all f.gas⟩

theorem Installed.tariff (gate : Installed c d) (img : j.ledger.code f.codeAt = c)
    (native : precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (path : IR.FinishedFrom ⟨5,[],[]⟩ c (Pure.input f) (context j f)
      (project j f.owner) cap rev data s) : Tariff j f (115+cap) rev data s := by
  obtain ⟨cost,need,price,bound,h⟩ := path
  exact ⟨115+cost,115+need,by omega,by omega,
    fun gas => gate.receiptAt (f := {f with gas}) img native free h⟩

theorem Installed.receipt (gate : Installed c d) (img : j.ledger.code f.codeAt = c)
    (native : precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (path : IR.FinishedFrom ⟨5,[],[]⟩ c (Pure.input f) (context j f)
      (project j f.owner) cap rev data s) : LocalReceipt j f (115+cap) rev data s :=
  (gate.tariff img native free path).current

theorem Installed.exception (gate : Installed c d) (img : j.ledger.code f.codeAt = c)
    (native : precompile f.codeAt = false) (free : j.ledger.state.transient f.owner 0 = 0)
    (path : ∀ gas, EVM.Storage.drive c (Pure.input f) (context j f) (project j f.owner)
      (gas+1) gas ⟨5,[],[]⟩ (project j f.owner) = (.exception,project j f.owner)) :
    run j f = some ⟨j,.exception,0,[]⟩ := by
  subst c
  rw [gate.run_open native free]
  split
  · rfl
  exact (eval_storage_at (j := j) (f := f) (path (f.gas-115)) (by simp)).trans
    (by simp [observe,Pure.observed])

end FormalEVM.World.Execution.Gate

