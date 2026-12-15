import FormalEVM.IR.Auto.World

namespace TestAutoWorld
open FormalEVM IR.Auto World.Execution

variable {d : DSL.Contract} {l : Layout} {c : EVM.Bytes} {j : State} {f : World.Frame}
  {m : DSL.Method} {t : EVM.Storage.State} {errors : List DSL.ErrorDef}
  {entries : List Occurrence}

-- Repeated execution of the same code and storage with different calldata and sender.
example (cert : Runtime d l c) (h : WorldReady d l c j f)
    (g : World.Frame) (owner : g.owner = f.owner) (codeAt : g.codeAt = f.codeAt) :
    ∃ o p, run j f = some o ∧ run o.pending g = some p ∧
      (o.exit.success = false → o.pending = j) ∧
      (g.readOnly = true → p.pending.ledger.state.current = o.pending.ledger.state.current) ∧
      WorldReady d l c p.pending g := by
  obtain ⟨o,a,first⟩ := cert.receipt h
  obtain ⟨p,b,second⟩ := cert.receipt (first.ready.reframe owner codeAt)
  exact ⟨o,p,a,b,first.rollback,second.static,second.ready⟩

-- A missed selector can never succeed, even with a large budget.
example (cert : Runtime d l c) (h : WorldReady d l c j f)
    (miss : ∀ a ∈ d.methods, ¬IR.StaticABI.Decodes a (World.Pure.input f))
    (funded : 500 ≤ f.gas) : ∃ gas, run j f = some ⟨j,.reverted [],gas,[]⟩ := by
  obtain ⟨cost,need,_,bound,exec⟩ := ((cert.world h).unmatched miss).current
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans bound funded)),patch_project] at exec
  exact ⟨_,exec⟩

example (cert : Runtime d l c) (h : WorldReady d l c j f)
    (mem : m ∈ d.methods) (hit : IR.StaticABI.Decodes m (World.Pure.input f)) :
    ∃ r t trace entries, d.admits m.name
      (IR.Auto.context l (project j f.owner) (World.Execution.context j f) m (World.Pure.input f))
      [] ⟨r,trace⟩ (state l t) ∧ Good d l t ∧ WorldSettles j f m r t d.errors entries ∧
      Preserves l (project j f.owner) t ∧ Visible d r trace entries :=
  ((cert.world h).dispatch mem hit).2

example (path : WorldSettles j f m (.failure .staticViolation) t errors entries) :
    f.readOnly = true ∧ ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩ := by
  obtain ⟨ro,_,exec⟩ := path
  exact ⟨ro,exec⟩

example (path : WorldSettles j f m (.failure .empty) t errors entries) :
    ∃ cap, LocalReceipt j f cap true [] (project j f.owner) := by
  obtain ⟨_,cap,b⟩ := path
  exact ⟨cap,b.current⟩

example (name : String) (args : List Nat)
    (path : WorldSettles j f m (.failure (.typed name args)) t errors entries) :
    ∃ ty cap, (⟨name,ty⟩ : DSL.ErrorDef) ∈ errors ∧ ty.length = args.length ∧
      LocalReceipt j f cap true (payload ⟨name,ty⟩ args) (project j f.owner) := by
  obtain ⟨_,ty,cap,mem,arity,b⟩ := path
  exact ⟨ty,cap,mem,arity,b.current⟩

-- The same need and cost work for both low and high budgets.
example (n : Nat) (path : WorldSettles j f m (.success n) t errors entries) :
    t.logs = commitLogs f.owner.val j.ledger.state.logs entries ∧
    ∃ cost need, cost ≤ need ∧
      (∀ gas, gas < need → run j {f with gas} = some ⟨j,.exception,0,[]⟩) ∧
      (∀ gas, need ≤ gas → run j {f with gas} =
        some ⟨patch j f.owner t,.returned (response m n),gas-cost,[]⟩) := by
  obtain ⟨logs,_,_,cost,need,price,_,exec⟩ := path
  refine ⟨logs,cost,need,price,?_,?_⟩
  · intro gas short
    rw [exec,ite_eq_left short]
  · intro gas enough
    rw [exec,ite_eq_right (Nat.not_lt.mpr enough)]
    rfl

-- Negative controls on code identity, precompiles and original words.
example (wrong : j.ledger.code f.codeAt ≠ c) : ¬WorldReady d l c j f :=
  fun h => wrong h.installed

example : ¬WorldReady d l c j {f with codeAt := 1} := by
  intro h
  have ordinary := h.ordinary
  contradiction

example (bad : j.ledger.state.original f.owner 0 = EVM.modulus) :
    ¬WorldReady d l c j f := by
  intro h
  have small := h.original 0 (by decide)
  rw [bad] at small
  exact Nat.lt_irrefl _ small

#print axioms FormalEVM.IR.Auto.Runtime.world
#print axioms FormalEVM.IR.Auto.Runtime.receipt

example (cert : Runtime d l c) (h : WorldReady d l c j f)
    (o : Outcome) (exec : run j f = some o) (success : o.exit.success = true) :
    ∃ a ∈ d.methods, IR.StaticABI.Decodes a (World.Pure.input f) ∧
      ∃ n trace, d.admits a.name
        (IR.Auto.context l (project j f.owner) (World.Execution.context j f)
          a (World.Pure.input f)) [] ⟨.success n,trace⟩
        (state l (project o.pending f.owner)) ∧ o.exit = .returned (response a n) :=
  cert.success h o exec success

#print axioms FormalEVM.IR.Auto.Runtime.success
#print axioms FormalEVM.IR.Auto.Runtime.explains

end TestAutoWorld
