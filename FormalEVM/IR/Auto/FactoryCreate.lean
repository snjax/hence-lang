import FormalEVM.IR.Auto.FactoryEntry
import FormalEVM.IR.Auto.GuardSlot
import FormalEVM.IR.Auto.CopyInit

/-! Connect an arbitrary ABI call to the vacancy check and the exact
    initcode of the linked service. The guard and copy are checked on the
    image, independently of the assembler and the dispatch proof. -/
namespace FormalEVM.IR.Auto.FactoryEntry
open DSL.AtomicFactory EVM World.Execution

def Duplicate (cfg : Config) (code : Bytes) (base : Nat) : Prop :=
  ∀ (j : State) (f : World.Frame) (key : Nat), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    route cfg (World.Pure.input f) = some (.create key) → book j f key ≠ 0 →
    plan cfg (book j f) (.create key) = none ∧
    LocalCreate.run j f = some (
      let cost := base + Storage.sloadCost (j.warmSlot f.owner key)
      if f.gas < cost then ⟨j,.exception,0,[]⟩ else ⟨j,.reverted [],f.gas-cost,[]⟩)

variable {cfg : Config} {code boot rt : Bytes} {get make : Site}

theorem Dispatch.duplicate (h : Dispatch cfg code get make)
    (guarded : GuardSlot.check code make.pc = true) :
    Duplicate cfg code (make.cost + 18) := by
  intro j f key img ordinary call busy
  have prefixPath := h.2 (World.Pure.input f)
  rw [Matches,call] at prefixPath
  refine ⟨by simp [plan,busy],?_⟩
  have run := GuardSlot.occupied guarded prefixPath.1 busy img ordinary
  rw [show GuardSlot.cost j f key make.cost + 5 =
    make.cost + 18 + Storage.sloadCost (j.warmSlot f.owner key) by unfold GuardSlot.cost; omega] at run
  exact run

/-- A continuation cannot run until all instructions through CODECOPY have
    been paid. At that point it receives the exact memory and remaining gas. -/
def paid (make : Site) (boot : Bytes) (j : State) (f : World.Frame) (key : Nat) :=
  GuardSlot.cost j f key make.cost + CopyInit.fee boot

def childSite (code boot : Bytes) (make : Site) (j : State) (f : World.Frame) (key : Nat) :=
  applyStorage (start j f) (paid make boot j f key)
    (CopyInit.frame code (GuardSlot.after code make.pc) boot key)
    ((project j f.owner).touch key)

def ToCreate (cfg : Config) (code boot rt : Bytes) (make : Site) : Prop :=
  ∀ (j : State) (f : World.Frame) (key : Nat), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    route cfg (World.Pure.input f) = some (.create key) → book j f key = 0 →
    let cost := paid make boot j f key
    let p := childSite code boot make j f key
    plan cfg (book j f) (.create key) = some (.deploy (setupData cfg key)) ∧
    (CreateBoot.Ready p → LocalCreate.step p = CreateBoot.result p 0 [key] boot rt) ∧
    (∀ result : Option Outcome,
      (cost ≤ f.gas → ∀ n, f.gas - cost < n → LocalCreate.drive j n p = result) →
      LocalCreate.run j f = if f.gas < cost then some ⟨j,.exception,0,[]⟩ else result)

theorem Dispatch.toCreate (h : Dispatch cfg code get make)
    (guarded : GuardSlot.check code make.pc = true)
    (copied : CopyInit.checked code (GuardSlot.after code make.pc) boot = true)
    (child : Proof.Inventory.Boot.checked CreateBoot.emptyPlan CreateBoot.noSlot boot rt = true) :
    ToCreate cfg code boot rt make := by
  intro j f key img ordinary call free
  have prefixPath := h.2 (World.Pure.input f)
  rw [Matches,call] at prefixPath
  have nz : key ≠ 0 := by
    rw [classify h.1] at call
    unfold choose at call
    grind
  refine ⟨by simp [plan,nz,free],?_,?_⟩
  · exact CopyInit.step copied child img rfl
  · intro result tail
    exact CopyInit.run copied (GuardSlot.vacantPath guarded prefixPath.1 free) img ordinary tail

end FormalEVM.IR.Auto.FactoryEntry
