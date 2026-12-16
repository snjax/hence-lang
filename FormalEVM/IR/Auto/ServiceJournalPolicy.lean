import FormalEVM.IR.Auto.ServiceJournal
import FormalEVM.World.CodeImages

/-! Prove readiness of the whole series from a per-request check. The check
    can depend on credited balances and the current storage representation.
    The emitted theorem need not take successful calls or receipts as input. -/
namespace FormalEVM.IR.Auto.ServiceReplay
open World World.Execution
attribute [local irreducible] run project

def Eligible (owner : Address) (allowed check : Domain) (j : State) : List Request → Prop
  | [] => True
  | i :: rest =>
    i.payable j ∧ i.frame.owner = owner ∧ i.frame.codeAt = owner ∧
      allowed (i.credit j) i.frame ∧ check (i.credit j) i.frame ∧
      ∀ o, run (i.credit j) i.frame = some o → Eligible owner allowed check (i.settle j o) rest

variable {owner : Address} {j : State} {inputs : List Request} {allowed check : Domain}
    {raw deps body p} {α : Type} {ready : EVM.Storage.State → α → Prop}
    {step : Relation α} {s : α}

def Sufficient (body : EVM.Bytes) (allowed : Domain) (ready : EVM.Storage.State → α → Prop)
    (check : Domain) :=
  ∀ ⦃j f a⦄, Installed body j f → allowed j f → ready (project j f.owner) a →
    check j f → Coverage.Children j f

theorem Eligible.toReady (fit : Eligible owner allowed check j inputs)
    (safe : Safety raw deps body) (src : DSL.Service.Translation raw deps p)
    (rule : SuccessRule body p allowed ready step)
    (same : ∀ {a b : EVM.Storage.State} {z}, ready a z → b.current = a.current → ready b z)
    (initial : ready (project j owner) s)
    (img : j.ledger.code owner = body) (native : Calls.precompile owner = false)
    (covers : Sufficient body allowed ready check) :
    ReadyJournal owner allowed j inputs := by
  induction inputs generalizing j s with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨funds,own,addr,domain,test,tail⟩ := fit
    have image : Installed body (i.credit j) i.frame :=
      ⟨addr.trans own.symm, by rw [i.images,addr,img], by rw [addr,native]⟩
    have before : ready (project (i.credit j) i.frame.owner) s :=
      same initial (by simp only [project, i.slots, own])
    refine ⟨funds,own,addr,domain,covers image domain before test,?_⟩
    intro o ran
    obtain ⟨t,_,post,finish⟩ := safe.transition src rule image domain before ran
    have next : ready (i.record j o).after (if i.keep then t else s) := by
      change ready (project (if i.keep then o.finish (i.credit j) else i.credit j) i.frame.owner) _
      rw [finish]
      split
      · exact post
      · exact before
    exact ih (tail o ran) (same next (by rw [i.stored,own]; unfold project; rfl)) (by rw [Request.installed ran,img])

theorem Sufficient.images {table : List Bytes} (cert : Coverage.accepts body = true)
    (checked : table.all Coverage.accepts = true) :
    Sufficient body allowed ready fun k f =>
      Coverage.UsesImages (body :: table) k f ∧ Coverage.Ordinary k f :=
  fun _ _ _ _ _ _ test => Coverage.network_children
    (.of_images (by simp [cert,checked]) test.1 test.2)

theorem Sufficient.orElse {other : Domain} (a : Sufficient body allowed ready check)
    (b : Sufficient body allowed ready other) :
    Sufficient body allowed ready (fun k f => check k f ∨ other k f) :=
  fun _ _ _ img fit rep test => test.elim (a img fit rep) (b img fit rep)

end FormalEVM.IR.Auto.ServiceReplay
