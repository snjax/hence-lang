import FormalEVM.Market.Table
import FormalEVM.World.GateTree

namespace FormalEVM.Market
open World World.Execution World.Calls IR
open DSL.Exchange.Full (program)
open IR.ServiceRoute (route)

variable {j : State} {f : World.Frame} {m : Bucket.Method}

def entered (j : State) (f : World.Frame) (pc : Nat) : Process :=
  next (start j f) (GatedBucket.fee plan f) ⟨pc,[Region.sig (Pure.input f)],[]⟩ j

def continueAt (j : State) (f : World.Frame) (pc : Nat) : Option Outcome :=
  if j.ledger.state.transient f.owner 0 = 0 then
    if f.gas < GatedBucket.fee plan f then some ⟨j,.exception,0,[]⟩
    else eval j (entered j f pc)
  else some (Gate.refusal j f.gas)

/-- The selector result is provisional. A full hit still has to pass the
    method's size, value and typed argument checks. -/
theorem dispatch (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false) :
    run j f = continueAt j f (GatedBucket.target plan (Pure.input f)) ∧
    GatedService.Decision program plan (Pure.input f) (GatedBucket.target plan (Pure.input f)) ∧
    GatedBucket.fee plan f ≤ 255 :=
  ⟨GatedBucket.dispatch checked img native,GatedService.classify checked wired (pc := 2198) rfl _,
    Nat.add_le_add_left (GatedBucket.cost_bound checked bounded _) 115⟩

theorem chosen (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (member : m ∈ plan.methods) (tag : Region.sig (Pure.input f) = m.tag) :
    run j f = continueAt j f m.pc := by
  have pick := (GatedBucket.selected checked).mpr ⟨member,tag⟩
  rw [(dispatch img native).1]
  simp only [GatedBucket.target,pick,Option.map_some,Option.getD_some]

theorem receive (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (empty : f.data = []) :
    route program (Pure.input f) = (.empty,[]) ∧ run j f = continueAt j f 2198 := by
  have zero : (Pure.input f).data = [] := empty
  have miss := GatedBucket.short (i := Pure.input f) checked (by simp [zero])
  refine ⟨ServiceRoute.empty zero,?_⟩
  rw [(dispatch img native).1]
  simp only [GatedBucket.target,miss,Option.map_none,Option.getD_none,GatedBucket.absent,
    zero,List.length_nil,↓reduceIte]
  rfl

theorem unknown (img : j.ledger.code f.codeAt = code) (native : Calls.precompile f.codeAt = false)
    (free : j.ledger.state.transient f.owner 0 = 0) (nonempty : f.data ≠ [])
    (miss : Bucket.select plan (Pure.input f) = none) :
    route program (Pure.input f) = (.invalid,[]) ∧
    run j f = if f.gas < GatedBucket.fee plan f + 5 then some ⟨j,.exception,0,[]⟩
              else some ⟨j,.reverted [],f.gas - (GatedBucket.fee plan f + 5),[]⟩ :=
  ⟨(GatedService.miss checked wired miss nonempty).1,
    GatedBucket.denied checked img native free miss (.inl (by simpa using nonempty))⟩

/-- Descendants of a paid call or static read cannot use a locked
    Exchange as a view oracle. No assumption about their ABI is required. -/
theorem isolation {p : Process} {t : Call} {a : Outcome}
    (img : p.journal.ledger.code p.env.owner = code)
    (busy : Gate.locked p.journal p.env.owner) (call : Entered p t)
    (direct : t.msg.kind ≠ .delegateCall) (ran : run t.entry t.child = some a) :
    Gate.Covered p.env.owner t.entry t.child a :=
  Gate.externalCall (img.symm ▸ installed) busy call direct ran

end FormalEVM.Market

