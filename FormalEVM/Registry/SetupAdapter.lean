import FormalEVM.IR.Auto.FactoryRun
import FormalEVM.Registry.SetupRun

/-! Discharge the CALL left by the factory compiler with an independently
    verified, all-budget setup method. The parent still checks the actual
    call fee and depth and may revert even after the child has succeeded. -/
namespace FormalEVM
open World World.Execution IR.Auto

namespace IR.Auto.FactoryFinalize

/-- A leaf setup either commits for exactly `cost` gas or exhausts its grant.
    Both outcomes rule out nested calls and specify the entire journal. -/
def response (entry post : State) (grant cost : Nat) : Outcome :=
  if grant < cost then ⟨entry,.exception,0,[]⟩ else ⟨post,.returned [],grant-cost,[]⟩

def Child (p : Process) (addr : Address) (args : Bytes) (cost : Nat) (post : State) : Prop :=
  run (AbiCall.entry p addr) (AbiCall.child p addr args) =
    some (response (AbiCall.entry p addr) post (AbiCall.grant p addr) cost)

def closedCall (code : Bytes) (pc : Nat) (j : State) (p : Process)
    (addr : Address) (key off : Nat) (args : Bytes) (cost : Nat) (post : State) : Option Outcome :=
  if p.env.gas < AbiCall.fee p addr then some ⟨j,.exception,0,p.observations⟩
  else if p.journal.depth+1 > 1024 then
    Gate.rejected j (AbiCall.declined p addr [addr.val,key]) 26
  else
    let a := response (AbiCall.entry p addr) post (AbiCall.grant p addr) cost
    result code pc j (resumed p addr key off args a) (if a.exit.success then 1 else 0) addr.val key

theorem Child.call {p : Process} {addr : Address} {args : Bytes} {cost : Nat} {post : State}
    (h : Child p addr args cost post) (code : Bytes) (pc : Nat) (j : State) (key off : Nat) :
    FactoryFinalize.call code pc j p addr key off args =
      closedCall code pc j p addr key off args cost post := by
  unfold Child at h
  rw [FactoryFinalize.call,h]
  rfl

end IR.Auto.FactoryFinalize

namespace Registry.Setup.Adapter

/-- State required at the beginning of an arbitrary payload encoder.
    The address may already be warm. Only its storage keys must be cold. -/
structure Site (p : Process) (pool asset : Address) : Prop where
  image : p.journal.ledger.code pool = Market.code
  ordinary : Calls.precompile pool = false
  free : p.journal.ledger.state.transient pool 0 = 0
  token : asset.val ≠ 0
  creator : p.env.owner.val ≠ 0
  fresh : p.journal.ledger.state.current pool = fun _ => 0
  cold : p.journal.warmSlot pool = fun _ => false
  original : p.journal.ledger.state.original pool = fun _ => 0
  writable : p.env.readOnly = false

variable {p : Process} {pool asset : Address} {cfg : DSL.AtomicFactory.Config}

theorem Site.advance (h : Site p pool asset) (gas : Nat) (cpu : EVM.Frame) :
    Site (next p gas cpu p.journal) pool asset :=
  ⟨h.image,h.ordinary,h.free,h.token,h.creator,h.fresh,h.cold,h.original,h.writable⟩

def post (cfg : DSL.AtomicFactory.Config) (p : Process) (pool asset : Address) :=
  configured (AbiCall.entry p pool)
    (AbiCall.child p pool (IR.FactoryABI.setupData cfg asset.val)) asset

theorem Site.child (h : Site p pool asset) (sig : FactoryRun.sig cfg = 0x66d38203) :
    FactoryFinalize.Child p pool (IR.FactoryABI.setupData cfg asset.val) 44496
      (post cfg p pool asset) := by
  have request : Pure.input (AbiCall.child p pool (IR.FactoryABI.setupData cfg asset.val)) =
      input asset := by
    unfold FactoryRun.sig at sig
    rw [IR.FactoryABI.setupData,sig]
    rfl
  exact freshCall (j := AbiCall.entry p pool) h.image h.ordinary h.free request
    h.token h.creator h.fresh h.cold h.original h.writable

def closedSetup (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (pool asset : Address) : Option Outcome :=
  let q := SetupPayload.prepared p code pc boot (FactoryRun.sig cfg) pool asset.val
  if p.env.gas < SetupPayload.fee code pc boot (FactoryRun.sig cfg) then
    some ⟨j,.exception,0,p.observations⟩
  else FactoryFinalize.closedCall code (SetupPayload.after code pc (FactoryRun.sig cfg)+2) j q
    pool asset.val (SetupPayload.offset code pc) (IR.FactoryABI.setupData cfg asset.val)
    44496 (post cfg q pool asset)

theorem Site.setup (h : Site p pool asset) (sig : FactoryRun.sig cfg = 0x66d38203)
    (code boot : Bytes) (pc : Nat) (j : State) :
    FactoryRun.setup cfg code boot pc j p pool asset.val =
      closedSetup cfg code boot pc j p pool asset := by
  let q := SetupPayload.prepared p code pc boot (FactoryRun.sig cfg) pool asset.val
  have ready : Site q pool asset := h.advance _ _
  simp only [FactoryRun.setup,closedSetup]
  rw [(ready.child sig).call]

/-- Only these premises remain before CREATE. Installation establishes the
    code, current storage and original storage. It retains the slot access list
    and transient state; neither is assumed empty merely because code was absent. -/
structure Environment (p : Process) (asset : Address) : Prop where
  ordinary : Calls.precompile (CreateBoot.destination p) = false
  free : p.journal.ledger.state.transient (CreateBoot.destination p) 0 = 0
  cold : p.journal.warmSlot (CreateBoot.destination p) = fun _ => false
  token : asset.val ≠ 0
  creator : p.env.owner.val ≠ 0

open CreateBoot in
theorem Environment.installed (h : Environment p asset) (ready : Ready p) (size gas : Nat) :
    Site (resumed p 0 size [asset.val] (CreateBoot.installed p Market.code)
      (destination p).val gas) (destination p) asset := by
  have image := installed_image p Market.code
  refine ⟨image.1,h.ordinary,h.free,h.token,h.creator,image.2.2,?_,?_,ready.writable⟩
  · simp only [resumed,CreateBoot.installed,LocalCreate.install,ite_true,h.cold]
  · simp only [resumed,CreateBoot.installed,LocalCreate.install,ite_true]

def closedAfter (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (pc : Nat)
    (j : State) (p : Process) (addr asset : Address) : Option Outcome :=
  if addr.val = 0 then Gate.rejected j p 24
  else if p.journal.ledger.code addr = [] then Gate.rejected j p 143
  else if p.env.gas < 138 then some ⟨j,.exception,0,p.observations⟩
  else
    let start := CheckCreated.after code pc
    let q := next p 138 ⟨start,[addr.val,asset.val],p.cpu.memory⟩ p.journal
    closedSetup cfg code boot start j q addr asset

theorem Site.after (h : Site p pool asset) (sig : FactoryRun.sig cfg = 0x66d38203)
    (code boot : Bytes) (pc : Nat) (j : State) :
    FactoryRun.after cfg code boot pc j p pool asset.val =
      closedAfter cfg code boot pc j p pool asset := by
  simp only [FactoryRun.after,closedAfter,(h.advance _ _).setup sig]

open CreateBoot in
def closedReceipt (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (j : State)
    (p : Process) (asset : Address) : Option Outcome :=
  let cost := LocalCreate.cost boot 0 boot.length
  let budget := p.env.gas - cost
  if p.env.gas < cost then some ⟨j,.exception,0,p.observations⟩
  else if budget - budget / 64 < need Market.code then
    Gate.rejected j (resumed p 0 boot.length [asset.val] (attempted p) 0 (budget/64)) 24
  else
    let addr := destination p
    let q := resumed p 0 boot.length [asset.val] (installed p Market.code) addr.val
      (budget - need Market.code)
    closedAfter cfg code boot (p.cpu.pc+1) j q addr asset

theorem receipt {code boot : Bytes} {j : State} (sig : FactoryRun.sig cfg = 0x66d38203)
    (ready : CreateBoot.Ready p) (h : Environment p asset) :
    FactoryRun.receipt cfg code boot Market.code j p asset.val =
      closedReceipt cfg code boot j p asset := by
  simp only [FactoryRun.receipt,closedReceipt,(h.installed ready _ _).after sig]

open FactoryEntry in
def Creates (cfg : DSL.AtomicFactory.Config) (code boot : Bytes) (make : FactoryEntry.Site) : Prop :=
  ∀ (j : State) (f : World.Frame) (asset : Address), j.ledger.code f.codeAt = code →
    Calls.precompile f.codeAt = false →
    FactoryEntry.route cfg (Pure.input f) = some (.create asset.val) → book j f asset.val = 0 →
    let p := childSite code boot make j f asset.val
    CreateBoot.Ready p → Environment p asset →
    LocalCreate.run j f = if f.gas < paid make boot j f asset.val then some ⟨j,.exception,0,[]⟩
      else closedReceipt cfg code boot j p asset

theorem creates {code boot : Bytes} {make : FactoryEntry.Site}
    (h : FactoryRun.Creates cfg code boot Market.code make)
    (sig : FactoryRun.sig cfg = 0x66d38203) : Creates cfg code boot make := by
  intro j f token img ordinary op free q ready env
  rw [h j f token.val img ordinary op free ready,receipt sig ready env]

end Registry.Setup.Adapter
end FormalEVM
