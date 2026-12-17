import FormalEVM.IR.Auto.ServiceLimits
import FormalEVM.IR.Auto.ServiceDecoder
import FormalEVM.DSL.Exchange.Exact
import FormalEVM.World.GateWrites

/-! Replay the actual route entry up to the jump to registry lookup or
    direct guards. The selected pricing continuation is a PC, not a model. -/
namespace FormalEVM.IR.Auto.ServiceRoutes
open DSL.Exchange EVM World.Execution ServiceReplay
open FormalEVM.World hiding Bytes

inductive Test
  | input (g : Guard)
  | nonzero
  | notSelf

def passesAt (d : Snapshot) (peer : Nat) : List Test → Prop
  | [] => True
  | .input g :: gs => g.holds d ∧ passesAt d peer gs
  | .nonzero :: gs => peer ≠ 0 ∧ passesAt d peer gs
  | .notSelf :: gs => peer ≠ d.owner ∧ passesAt d peer gs

open ServiceLimits (Bound)

structure Hop where
  reader : Decoder
  lookup : Bool
  exact : Exact
  transfer : Bool
  shared : List Test
  limits : List Bound
  resume : Nat
  pricing : Nat

def Hop.target (h : Hop) (d : Snapshot) := arg d (if h.transfer then 5 else 4)
def Hop.recipient (h : Hop) (d : Snapshot) := if h.transfer then arg d 4 else d.caller

def Hop.checked (h : Hop) (code : Bytes) (bad : Nat) : Prop :=
  ∀ d : Snapshot, CheckedPath code d ⟨h.reader.start,[],[]⟩
    (fits h.reader.types d.input ∧ h.reader.extra d) h.reader.finish bad [h.target d,h.recipient d]

def Hop.jump (h : Hop) (code : Bytes) (find : Nat) : Prop :=
  ∀ d : Snapshot, ReadPath code d ⟨h.reader.finish+4,[h.target d,h.recipient d],[]⟩
    (if h.lookup then 17 else 11)
    (if h.lookup then ⟨find,[h.target d,h.resume,h.recipient d],[]⟩
     else ⟨h.resume,[h.target d,h.recipient d],[]⟩)

def sharedPath (code : Bytes) (resume pricing bad : Nat) (tests : List Test) : Prop :=
  ∀ (d : Snapshot) (peer recipient : Nat) (m : Bytes),
    CheckedPath code d ⟨resume,[peer,recipient],m⟩ (passesAt d peer tests)
      pricing bad [peer,recipient] m

structure EntryPath (h : Hop) (code : Bytes) (bad find : Nat) : Prop where
  check : h.checked code bad
  acquire : Gate.Acquire code h.reader.finish
  jump : h.jump code find
  positive : ∀ d peer, h.exact = .input → h.reader.extra d → passesAt d peer h.shared →
    0 < arg d 0
  resume : h.resume ∈ jumpdests code
  guard : sharedPath code h.resume h.pricing bad h.shared

abbrev Sites := Exact → Nat × Nat

def Hop.valid (r : Hop) (d : Snapshot) := fits r.reader.types d.input ∧ r.reader.extra d
def Hop.stack (r : Hop) (d : Snapshot) := [r.target d,r.recipient d]

variable {r : Hop} {code : Bytes} {reject find : Nat}

def Hop.arrival (r : Hop) (find : Nat) (p : Process) : Process :=
  let d := snapshot p
  let dst : EVM.Frame := if r.lookup then ⟨find,[r.target d,r.resume,r.recipient d],[]⟩
    else ⟨r.resume,r.stack d,[]⟩
  next (Gate.acquire p) (if r.lookup then 17 else 11) dst (Gate.acquire p).journal

theorem Hop.held (r : Hop) (find : Nat) (p : Process) :
    Gate.locked (r.arrival find p).journal p.env.owner := Gate.acquired p

/-- TSTORE in a static frame is exceptional. The cost to the next
    continuation includes the actual jump, with its saved return site. -/
def Hop.proceed (r : Hop) (find : Nat) (j : State) (p : Process) : Option World.Execution.Outcome :=
  if p.env.readOnly then some ⟨j,.exception,0,p.observations⟩
  else if p.env.gas < 105 + (if r.lookup then 17 else 11) then some ⟨j,.exception,0,p.observations⟩
  else eval j (r.arrival find p)

theorem EntryPath.eval {p : Process} (path : EntryPath r code reject find)
    (img : image p = code) (cpu : p.cpu = ⟨r.reader.finish,r.stack (snapshot p),[]⟩)
    (j : State) : eval j p = r.proceed find j p := by
  have lock : Gate.Acquire (image p) p.cpu.pc := by rw [img,cpu]; exact path.acquire
  have room : p.cpu.stack.length ≤ 1022 := by rw [cpu]; exact (by decide : 2 ≤ 1022)
  unfold Hop.proceed
  split
  · exact lock.static room (by assumption) j
  next write =>
    have trace : Gate.Linear p (105 + (if r.lookup then 17 else 11)) (r.arrival find p) := by
      refine (lock.path_rw room (Bool.eq_false_iff.mpr write)).trans ?_
      apply path.jump (snapshot p) (Gate.acquire p) img rfl
      change {p.cpu with pc := p.cpu.pc+4} = _
      rw [cpu]
      rfl
    by_cases short : p.env.gas < 105 + (if r.lookup then 17 else 11)
    · rw [ite_eq_left short]
      exact trace.low short j
    · rw [ite_eq_right short]
      exact trace.paid (Nat.le_of_not_lt short) j

end FormalEVM.IR.Auto.ServiceRoutes
