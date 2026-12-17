import FormalEVM.IR.Auto.CreateRefusal
import FormalEVM.IR.Auto.FactoryFinalize
import FormalEVM.IR.Auto.FactoryCreate

/-! Certified summary of the dynamically linked creation path. The only
    remaining interpreter call in its gas formula is the actual child. -/
namespace FormalEVM.IR.Auto.FactoryRun
open EVM World.Execution
set_option maxRecDepth 8000
set_option maxHeartbeats 140000

def sig (cfg : DSL.AtomicFactory.Config) := FactoryABI.selector cfg.setupABI

def checked (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat) :=
  let start := CheckCreated.after code pc
  CheckCreated.check code pc && SetupPayload.checked code start boot (sig cfg) &&
    FactoryFinalize.checked code (SetupPayload.after code start (sig cfg) + 2)

def setup (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (addr : World.Address) (key : Nat) : Option Outcome :=
  let q := SetupPayload.prepared p code pc boot (sig cfg) addr key
  if p.env.gas < SetupPayload.fee code pc boot (sig cfg) then some ⟨j,.exception,0,p.observations⟩
  else FactoryFinalize.call code (SetupPayload.after code pc (sig cfg)+2) j q addr key
    (SetupPayload.offset code pc) (FactoryABI.setupData cfg key)

variable {cfg : DSL.AtomicFactory.Config} {code boot rt : Bytes} {pc key fuel : Nat}
  {j : State} {p : Process} {addr : World.Address}

theorem setupRun (arg : SetupPayload.checked code pc boot (sig cfg) = true)
    (done : FactoryFinalize.checked code (SetupPayload.after code pc (sig cfg)+2) = true)
    (img : image p = code)
    (cpu : p.cpu = ⟨pc,[addr.val,key],Storage.extend boot 0 boot.length⟩)
    (room : p.env.gas < fuel) :
    LocalCreate.drive j fuel p = setup cfg code boot pc j p addr key := by
  unfold setup
  apply SetupPayload.drive (cfg := cfg) arg img cpu j room
  intro q _ n enough
  have fits : 32 ≤ q.cpu.memory.length := by
    have h := SetupPayload.fits arg key
    change 32 ≤ (SetupPayload.memory code pc boot (sig cfg) key).length
    omega
  exact FactoryFinalize.invoke done img rfl fits enough

def after (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (addr : World.Address) (key : Nat) : Option Outcome :=
  if addr.val = 0 then Gate.rejected j p 24
  else if p.journal.ledger.code addr = [] then Gate.rejected j p 143
  else if p.env.gas < 138 then some ⟨j,.exception,0,p.observations⟩
  else
    let start := CheckCreated.after code pc
    let q := next p 138 ⟨start,[addr.val,key],p.cpu.memory⟩ p.journal
    setup cfg code boot start j q addr key

theorem afterRun (ok : checked cfg code boot pc = true)
    (img : image p = code)
    (cpu : p.cpu = ⟨pc,[addr.val,key],Storage.extend boot 0 boot.length⟩)
    (warm : p.journal.warm addr = true)
    (room : p.env.gas < fuel) :
    LocalCreate.drive j fuel p = after cfg code boot pc j p addr key := by
  simp only [checked,Bool.and_eq_true] at ok
  obtain ⟨⟨tested,payload⟩,done⟩ := ok
  rw [after]
  split
  next zero =>
    rw [zero] at cpu
    exact CheckCreated.zero tested img cpu room
  next nz =>
    split
    next blank => exact CheckCreated.empty tested img cpu nz warm blank room
    next full =>
      rw [cpu]
      apply CheckCreated.success tested img cpu nz warm full room
      intro _ n enough
      exact setupRun payload done img rfl enough

open CreateBoot in
def receipt (cfg : DSL.AtomicFactory.Config) (code boot rt : Bytes) (j : State)
    (p : Process) (key : Nat) : Option Outcome :=
  let cost := LocalCreate.cost boot 0 boot.length
  let budget := p.env.gas - cost
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
  else if budget - budget / 64 < need rt then
    Gate.rejected j (resumed p 0 boot.length [key] (attempted p) 0 (budget/64)) 24
  else
    let addr := destination p
    let q := resumed p 0 boot.length [key] (installed p rt) addr.val (budget - need rt)
    after cfg code boot (p.cpu.pc+1) j q addr key

private theorem warmed (s : State) (owner target : World.Address) :
    (LocalCreate.attempt s owner target).warm target = true := by
  simp [LocalCreate.attempt,World.Calls.Journal.touch]

open CreateBoot in
theorem run (ok : checked cfg code boot (p.cpu.pc+1) = true)
    (img : image p = code) (mem : p.cpu.memory = boot)
    (fresh : destination p ≠ p.env.codeAt)
    (step : LocalCreate.step p = result p 0 [key] boot rt)
    (room : p.env.gas < fuel) :
    LocalCreate.drive j fuel p = receipt cfg code boot rt j p key := by
  cases fuel with
  | zero => omega
  | succ n =>
    have positive : 0 < LocalCreate.cost boot 0 boot.length := by unfold LocalCreate.cost; omega
    rw [LocalCreate.drive,step,result,mem,receipt]
    dsimp only
    by_cases unpaid : p.env.gas < LocalCreate.cost boot 0 boot.length
    · simp only [unpaid,↓reduceIte]
      rfl
    simp only [unpaid,↓reduceIte]
    by_cases exhausted : p.env.gas - LocalCreate.cost boot 0 boot.length -
        (p.env.gas - LocalCreate.cost boot 0 boot.length) / 64 < need rt
    · simp only [exhausted,↓reduceIte]
      let q := resumed p 0 boot.length [key] (attempted p) 0
        ((p.env.gas - LocalCreate.cost boot 0 boot.length)/64)
      have atPC : q.cpu = ⟨p.cpu.pc+1,[0,key],Storage.extend boot 0 boot.length⟩ := by
        simp only [q,resumed,mem]
      have low : q.env.gas < n := by
        change (p.env.gas - LocalCreate.cost boot 0 boot.length)/64 < n
        omega
      exact CheckCreated.zero (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        (p := q) img atPC low
    simp only [exhausted,↓reduceIte]
    let q := resumed p 0 boot.length [key] (installed p rt) (destination p).val
      (p.env.gas - LocalCreate.cost boot 0 boot.length - need rt)
    have here : image q = code := by
      change (if p.env.codeAt = destination p then rt else image p) = code
      rw [ite_eq_right (Ne.symm fresh),img]
    have atPC : q.cpu = ⟨p.cpu.pc+1,[(destination p).val,key],Storage.extend boot 0 boot.length⟩ := by
      simp only [q,resumed,mem]
    have warm : q.journal.warm (destination p) = true := by
      simp only [q,resumed,installed,LocalCreate.install,attempted,warmed]
    have low : q.env.gas < n := by
      change p.env.gas - LocalCreate.cost boot 0 boot.length - need rt < n
      omega
    exact afterRun (p := q) (addr := destination p) ok here atPC warm low

open FactoryEntry

def tailPC (code : Bytes) (make : Site) :=
  CopyInit.after code (GuardSlot.after code make.pc) + 1

def Creates (cfg : DSL.AtomicFactory.Config) (code boot rt : Bytes) (make : Site) : Prop :=
  ∀ (j : State) (f : World.Frame) (key : Nat), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    route cfg (World.Pure.input f) = some (.create key) → book j f key = 0 →
    let p := childSite code boot make j f key
    CreateBoot.Ready p →
    LocalCreate.run j f = if f.gas < paid make boot j f key then some ⟨j,.exception,0,[]⟩
      else receipt cfg code boot rt j p key

theorem creates {make : Site} (pre : ToCreate cfg code boot rt make)
    (ok : checked cfg code boot (tailPC code make) = true) (existsCode : code ≠ []) :
    Creates cfg code boot rt make := by
  intro j f key img ordinary op free p ready
  obtain ⟨_,step,preRun⟩ := pre j f key img ordinary op free
  have here : image p = code := img
  have fresh : CreateBoot.destination p ≠ p.env.codeAt := by
    intro eq
    have vacant := ready.blank
    rw [eq] at vacant
    exact existsCode (here.symm.trans vacant)
  apply preRun
  intro _ n room
  exact FactoryRun.run (p := p) ok here rfl fresh (step ready) room

/-- A vacant registry slot does not imply that CREATE may proceed.
    Check refusal against the same frame, including collisions and static calls. -/
def AllCreates (cfg : DSL.AtomicFactory.Config) (code boot rt : Bytes) (make : Site) : Prop :=
  ∀ (j : State) (f : World.Frame) (key : Nat), j.ledger.code f.codeAt = code →
    World.Calls.precompile f.codeAt = false →
    route cfg (World.Pure.input f) = some (.create key) → book j f key = 0 →
    let p := childSite code boot make j f key
    LocalCreate.run j f = if f.gas < paid make boot j f key then some ⟨j,.exception,0,[]⟩
      else if CreateBoot.admissible p then receipt cfg code boot rt j p key
      else CreateRefusal.receipt j p boot

theorem allCreates {make : Site} (pre : ToCreate cfg code boot rt make)
    (copied : CopyInit.checked code (GuardSlot.after code make.pc) boot = true)
    (ok : checked cfg code boot (tailPC code make) = true)
    (good : Creates cfg code boot rt make) : AllCreates cfg code boot rt make := by
  intro j f key img ordinary op free p
  by_cases yes : CreateBoot.admissible p = true
  · rw [ite_eq_left yes]
    exact good j f key img ordinary op free (CreateBoot.ready yes)
  rw [ite_eq_right yes]
  have bad : ¬ CreateBoot.Ready p := fun h =>
    yes (decide_eq_true ⟨h.writable,h.depth,h.nonce,h.vacant,h.blank⟩)
  have atCreate : (code[p.cpu.pc]?.getD 0) = 0xf0 := by
    simp only [CopyInit.checked,Bool.and_eq_true,decide_eq_true_eq] at copied
    exact copied.1.1.2
  apply (pre j f key img ordinary op free).2.2
  intro _ n room
  exact CreateRefusal.drive (key := key) bad img atCreate rfl rfl
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 room

end FormalEVM.IR.Auto.FactoryRun
