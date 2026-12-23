import Hence.IR.Auto.Spec
import Hence.World.GatedStorage

/- A generated scalar Runtime certifies the complete code, starting at PC 0.
   Lift its gas thresholds and physical journal to entered World frames.
   No extra gate, caller policy, or equality of code and storage addresses. -/
namespace Hence.IR.Auto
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

/-- Facts about the frame's actual, budget-dependent receipt. In particular
    even a semantic success that runs out of gas leaves the journal intact. -/
structure WorldPost (d : DSL.Contract) (l : Layout) (c : Bytes)
    (j : State) (f : World.Frame) (o : Outcome) : Prop where
  localOnly : o.pending = patch j f.owner (project o.pending f.owner)
  rollback : o.exit.success = false → o.pending = j
  static : f.readOnly = true → o.pending.ledger.state.current = j.ledger.state.current
  preserved : Preserves l (project j f.owner) (project o.pending f.owner)
  ready : WorldReady d l c o.pending f
  noCalls : o.observed = []
  remaining : o.gasLeft ≤ f.gas

/-- Reuse the physical postcondition with any new sender, calldata, value,
    gas and static mode at the same implementation and storage addresses. -/
theorem WorldReady.reframe {g : World.Frame} (h : WorldReady d l c j f)
    (owner : g.owner = f.owner) (codeAt : g.codeAt = f.codeAt) :
    WorldReady d l c j g := by
  constructor
  · rw [codeAt]; exact h.ordinary
  · rw [codeAt]; exact h.installed
  · rw [owner]; exact h.original
  · rw [owner]; exact h.good

private theorem WorldReady.exception (h : WorldReady d l c j f) :
    WorldPost d l c j f ⟨j,.exception,0,[]⟩ :=
  ⟨(patch_project ..).symm,fun _ => rfl,fun _ => rfl,.refl,h,rfl,Nat.zero_le _⟩

private theorem WorldReady.receiptOf {cap : Nat} {rev : Bool} {data : Bytes}
    (h : WorldReady d l c j f) (path : LocalReceipt j f cap rev data t)
    (valid : Good d l t) (keep : Preserves l (project j f.owner) t)
    (rollback : rev = true → t = project j f.owner)
    (ro : f.readOnly = true → t.current = (project j f.owner).current) :
    ∃ o, run j f = some o ∧ WorldPost d l c j f o := by
  obtain ⟨cost,need,_,_,eq⟩ := path
  split at eq
  · exact ⟨_,eq,h.exception⟩
  refine ⟨_,eq,?_,?_,?_,?_,?_,rfl,Nat.sub_le _ _⟩
  · exact (congrArg (patch j f.owner) (project_patch j f.owner t)).symm
  · cases rev
    · intro bad; contradiction
    · intro _
      exact (congrArg (patch j f.owner) (rollback rfl)).trans (patch_project ..)
  · intro static
    funext a
    change (if a = f.owner then t.current else j.ledger.state.current a) = _
    split
    next eq => rw [eq]; exact ro static
    · rfl
  · simpa only [project_patch] using keep
  · refine ⟨h.ordinary,h.installed,h.original,?_⟩
    simpa only [project_patch] using valid

private theorem WorldReady.reverted {cap : Nat} {data : Bytes}
    (h : WorldReady d l c j f)
    (path : Gate.Tariff j f cap true data (project j f.owner)) :
    ∃ o, run j f = some o ∧ WorldPost d l c j f o :=
  h.receiptOf path.current h.good .refl (fun _ => rfl) (fun _ => rfl)

/-- Total execution in the supported World fragment, including arbitrary
    malformed calls, static violations, and budgets below the stipend. -/
theorem Runtime.receipt (cert : Runtime d l c) (h : WorldReady d l c j f) :
    ∃ o, run j f = some o ∧ WorldPost d l c j f o := by
  rcases cert.world h with
    ⟨_,b⟩ | ⟨a,_,_,_,result,post,trace,logs,_,good,path,keep,_⟩
  · exact h.reverted b
  cases result with
  | failure err =>
    cases err with
    | staticViolation =>
      obtain ⟨_,_,all⟩ := path
      exact ⟨_,all f.gas,h.exception⟩
    | empty =>
      obtain ⟨_,_,b⟩ := path
      exact h.reverted b
    | typed name args =>
      obtain ⟨_,_,_,_,_,b⟩ := path
      exact h.reverted b
  | success n =>
    obtain ⟨_,ro,_,b⟩ := path
    exact h.receiptOf b.current good keep (by intro bad; contradiction) ro

theorem WorldSpec.unmatched (spec : WorldSpec d l j f)
    (miss : ∀ a ∈ d.methods, ¬StaticABI.Decodes a (World.Pure.input f)) :
    Gate.Tariff j f 500 true [] (project j f.owner) := by
  rcases spec with ⟨_,b⟩ | ⟨a,mem,dec,_⟩
  · exact b
  · exact (miss a mem dec).elim

theorem WorldSpec.dispatch (spec : WorldSpec d l j f)
    (mem : m ∈ d.methods) (hit : StaticABI.Decodes m (World.Pure.input f)) :
    (∀ n ∈ d.methods, StaticABI.Decodes n (World.Pure.input f) → m = n) ∧
    ∃ r t trace entries,
      d.admits m.name (context l (project j f.owner) (World.Execution.context j f)
        m (World.Pure.input f)) [] ⟨r,trace⟩ (state l t) ∧
      Good d l t ∧ WorldSettles j f m r t d.errors entries ∧
      Preserves l (project j f.owner) t ∧ Visible d r trace entries := by
  rcases spec with ⟨miss,_⟩ | ⟨a,_,_,unique,post⟩
  · exact (miss m mem hit).elim
  · rw [← unique m mem hit]
    exact ⟨unique,post⟩

/-- An exception is attributable to gas only when the *same* call finishes
    with a return or revert at a strictly higher frame budget. -/
def Short (j : State) (f : World.Frame) (o : Outcome) :=
  o.exit = .exception ∧ ∃ gas later, f.gas < gas ∧ run j {f with gas} = some later ∧
    ∃ data, later.exit = .returned data ∨ later.exit = .reverted data

def WorldReply (d : DSL.Contract) (j : State) (f : World.Frame) (o : Outcome)
    (m : DSL.Method) (r : DSL.Result) (entries : List Occurrence) : Prop :=
  match r with
  | .failure .staticViolation =>
    f.readOnly = true ∧ o.exit = .exception ∧ ∀ gas, run j {f with gas} = some ⟨j,.exception,0,[]⟩
  | .failure .empty => o.exit = .reverted []
  | .failure (.typed name args) =>
    ∃ ty, (⟨name,ty⟩ : DSL.ErrorDef) ∈ d.errors ∧ ty.length = args.length ∧
      o.exit = .reverted (payload ⟨name,ty⟩ args)
  | .success n =>
    o.exit = .returned (response m n) ∧
    o.pending.ledger.state.logs = commitLogs f.owner.val j.ledger.state.logs entries

/-- Classification at the actual budget. On an ABI match the DSL sees
    the projected final journal, including rollback on semantic failure. -/
def Explains (d : DSL.Contract) (l : Layout) (j : State) (f : World.Frame) (o : Outcome) :=
  Short j f o ∨
  ((∀ a ∈ d.methods, ¬StaticABI.Decodes a (World.Pure.input f)) ∧ o.exit = .reverted []) ∨
  ∃ m ∈ d.methods, StaticABI.Decodes m (World.Pure.input f) ∧
    ∃ r trace entries,
      d.admits m.name (context l (project j f.owner) (World.Execution.context j f)
        m (World.Pure.input f)) [] ⟨r,trace⟩ (state l (project o.pending f.owner)) ∧
      Visible d r trace entries ∧ WorldReply d j f o m r entries

variable {o : Outcome}

theorem tariffResult {cap : Nat} {rev : Bool} {data : Bytes}
    (b : Gate.Tariff j f cap rev data t) (exec : run j f = some o) :
    Short j f o ∨ (project o.pending f.owner = t ∧
      o.exit = if rev then .reverted data else .returned data) := by
  obtain ⟨cost,need,_,_,all⟩ := b
  have eq := Option.some.inj (exec.symm.trans (all f.gas))
  by_cases low : f.gas < need
  · rw [ite_eq_left low] at eq
    have later := all need
    rw [ite_eq_right (Nat.lt_irrefl _)] at later
    subst o
    exact .inl ⟨rfl,need,_,low,later,data,by cases rev <;> simp⟩
  · rw [ite_eq_right low] at eq
    subst o
    exact .inr ⟨project_patch ..,rfl⟩

theorem WorldSettles.replied (path : WorldSettles j f m r t d.errors entries)
    (exec : run j f = some o) :
    Short j f o ∨ (project o.pending f.owner = t ∧ WorldReply d j f o m r entries) := by
  cases r with
  | failure err =>
    cases err with
    | staticViolation =>
      obtain ⟨ro,eq,all⟩ := path
      have same := Option.some.inj (exec.symm.trans (all f.gas))
      subst o
      exact .inr ⟨eq.symm,ro,rfl,all⟩
    | empty =>
      obtain ⟨eq,_,b⟩ := path
      subst t
      exact tariffResult b exec
    | typed name args =>
      obtain ⟨eq,ty,_,mem,arity,b⟩ := path
      subst t
      exact (tariffResult b exec).imp_right fun hit => ⟨hit.1,ty,mem,arity,hit.2⟩
  | success n =>
    obtain ⟨logs,_,_,b⟩ := path
    exact (tariffResult b exec).imp_right fun hit =>
      ⟨hit.1,hit.2,(congrArg Storage.State.logs hit.1).trans logs⟩

/-- Inversion for an actual World receipt, with no guessed method or result. -/
theorem Runtime.explains (cert : Runtime d l c) (h : WorldReady d l c j f)
    (exec : run j f = some o) : Explains d l j f o := by
  rcases cert.world h with
    ⟨miss,b⟩ | ⟨a,mem,hit,_,result,post,trace,logs,adm,_,path,_,visible⟩
  · exact (tariffResult b exec).imp_right fun done => .inl ⟨miss,done.2⟩
  · rcases path.replied exec with short | ⟨eq,reply⟩
    · exact .inl short
    · exact .inr (.inr ⟨a,mem,hit,result,trace,logs,eq.symm ▸ adm,visible,reply⟩)

-- A successful World execution always has a matching method and a DSL
-- success over the actual post-state. No selector or semantic result given.
theorem Runtime.success (cert : Runtime d l c) (h : WorldReady d l c j f)
    (o : Outcome) (exec : run j f = some o) (success : o.exit.success = true) :
    ∃ a ∈ d.methods, StaticABI.Decodes a (World.Pure.input f) ∧
      ∃ n trace, d.admits a.name
        (context l (project j f.owner) (World.Execution.context j f)
          a (World.Pure.input f)) [] ⟨.success n,trace⟩
        (state l (project o.pending f.owner)) ∧ o.exit = .returned (response a n) := by
  rcases cert.explains h exec with
    ⟨bad,_⟩ | ⟨_,bad⟩ | ⟨a,mem,hit,r,trace,logs,adm,_,reply⟩
  · rw [bad] at success; contradiction
  · rw [bad] at success; contradiction
  cases r with
  | success n =>
    obtain ⟨ret,_⟩ := reply
    exact ⟨a,mem,hit,n,trace,adm,ret⟩
  | failure err =>
    cases err with
    | staticViolation =>
      obtain ⟨_,bad,_⟩ := reply
      rw [bad] at success; contradiction
    | empty =>
      change o.exit = .reverted [] at reply
      rw [reply] at success; contradiction
    | typed name args =>
      obtain ⟨_,_,_,bad⟩ := reply
      rw [bad] at success; contradiction

end Hence.IR.Auto
