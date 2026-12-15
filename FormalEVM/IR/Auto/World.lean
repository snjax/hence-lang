import FormalEVM.IR.Auto.Spec
import FormalEVM.World.GatedStorage

/- A generated scalar Runtime certifies the complete code, starting at PC 0.
   Lift its gas thresholds and physical journal to entered World frames.
   No extra gate, caller policy, or equality of code and storage addresses. -/
namespace FormalEVM.IR.Auto
open EVM World.Execution

/-- The caller supplies an entered journal. The balance transfer, access
    charge and available gas for entering the frame belong to its parent. -/
structure WorldReady (d : DSL.Contract) (l : Layout) (c : Bytes)
    (j : State) (f : World.Frame) : Prop where
  ordinary : World.Calls.precompile f.codeAt = false
  installed : j.ledger.code f.codeAt = c
  original : ∀ k, k < modulus → j.ledger.state.original f.owner k < modulus
  good : Good d l (project j f.owner)

variable {d : DSL.Contract} {l : Layout} {c : Bytes} {j : State} {f : World.Frame}
  {m : DSL.Method} {r : DSL.Result} {t : Storage.State} {entries : List Occurrence}

/-- Single uniform charge and threshold, including the SSTORE stipend check.
    Gate.Tariff.current specializes the result to LocalReceipt at f.gas. -/
theorem WorldReady.tariff {cap : Nat} {rev : Bool} {data : Bytes}
    (h : WorldReady d l c j f)
    (path : Finished c (World.Pure.input f) (World.Execution.context j f)
      (project j f.owner) cap rev data t) :
    Gate.Tariff j f cap rev data t := by
  obtain ⟨cost,need,price,bound,all⟩ := path
  refine ⟨cost,need,price,bound,fun gas => ?_⟩
  have eq : localRun j {f with gas} = if gas < need then (.exception,project j f.owner)
      else (.done rev data (gas-cost),t) := by
    change Storage.run (j.ledger.code f.codeAt) (World.Pure.input f)
      (World.Execution.context j f) gas (project j f.owner) = _
    rw [h.installed,Storage.run,all]
  exact (of_storage (f := {f with gas}) h.ordinary eq
    (by split <;> simp [observe,World.Pure.observed])).1

/-- A static violation consumes the whole frame at every budget. All other
    outcomes have a finite threshold and an exact ABI response above it. -/
def WorldSettles (j : State) (f : World.Frame) (m : DSL.Method) (r : DSL.Result)
    (t : Storage.State) (errors : List DSL.ErrorDef) (entries : List Occurrence) : Prop :=
  let s := project j f.owner
  match r with
  | .failure .staticViolation =>
    f.readOnly = true ∧ t = s ∧
      ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
  | .failure .empty => t = s ∧ ∃ cap, Gate.Tariff j f cap true [] s
  | .failure (.typed name args) =>
    t = s ∧ ∃ ty cap, (⟨name,ty⟩ : DSL.ErrorDef) ∈ errors ∧ ty.length = args.length ∧
      Gate.Tariff j f cap true (payload ⟨name,ty⟩ args) s
  | .success n =>
    t.logs = commitLogs f.owner.val s.logs entries ∧
    (f.readOnly = true → t.current = s.current) ∧
    ∃ cap, Gate.Tariff j f cap false (response m n) t

theorem WorldReady.settles (h : WorldReady d l c j f)
    (path : Settles c (World.Pure.input f) (World.Execution.context j f)
      (project j f.owner) m r t d.errors entries) :
    WorldSettles j f m r t d.errors entries := by
  cases r with
  | failure err =>
    cases err with
    | staticViolation =>
      obtain ⟨ro,eq,all⟩ := path
      exact ⟨ro,eq,fun gas =>
        localException (f := {f with gas}) h.ordinary h.installed (all gas)⟩
    | empty =>
      obtain ⟨eq,cap,b⟩ := path
      exact ⟨eq,cap,h.tariff b⟩
    | typed name args =>
      obtain ⟨eq,ty,cap,mem,arity,b⟩ := path
      exact ⟨eq,ty,cap,mem,arity,h.tariff b⟩
  | success n =>
    obtain ⟨logs,ro,cap,b⟩ := path
    exact ⟨logs,ro,cap,h.tariff b⟩

/-- The full ABI domain. On a matching method the DSL state and trace refer
    to the semantic outcome, even when this frame's actual budget is short. -/
def WorldSpec (d : DSL.Contract) (l : Layout) (j : State) (f : World.Frame) : Prop :=
  let i := World.Pure.input f
  let s := project j f.owner
  ((∀ m ∈ d.methods, ¬StaticABI.Decodes m i) ∧ Gate.Tariff j f 500 true [] s) ∨
  ∃ m ∈ d.methods, StaticABI.Decodes m i ∧
    (∀ n ∈ d.methods, StaticABI.Decodes n i → m = n) ∧
    ∃ r t trace entries,
      d.admits m.name (context l s (World.Execution.context j f) m i) []
        ⟨r,trace⟩ (state l t) ∧
      Good d l t ∧ WorldSettles j f m r t d.errors entries ∧
      Preserves l s t ∧ Visible d r trace entries

theorem Runtime.world (cert : Runtime d l c) (h : WorldReady d l c j f) :
    WorldSpec d l j f := by
  rcases cert (World.Pure.input f) (World.Execution.context j f) (project j f.owner)
      ⟨f.sender.isLt,f.owner.isLt,h.original⟩ h.good with
    ⟨unmatched,b⟩ | ⟨a,mem,dec,uniq,result,post,trace,logs,adm,good,path,keep,visible⟩
  · exact .inl ⟨unmatched,h.tariff b⟩
  · exact .inr ⟨a,mem,dec,uniq,result,post,trace,logs,adm,good,h.settles path,keep,visible⟩

end FormalEVM.IR.Auto
