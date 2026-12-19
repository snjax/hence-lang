import FormalEVM.World.Window
import FormalEVM.IR.Auto.Remote.Memory
import FormalEVM.IR.Auto.FrameLink

/-! The read interface leaves all foreign state and code abstract. The
    simulator calls World.run, including on unrecognized bytecode. A result
    of none is only admissible at an actual unsupported child frame. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem _root_.FormalEVM.World.Execution.Gate.screenOf {c : EVM.Bytes}
    (strict : ∃ d, Gate.Installed c d) : Gate.Screened c := by
  obtain ⟨_,gate⟩ := strict
  exact gate.screened

def base (j : State) (f : World.Frame) (held : Bool) :=
  if held then writeTransient j f.owner 0 1 else j

/-- The lift keeps the complete local slot projection. The access list can
    change after a static subcall, even though the ledger cannot. -/
structure Point (j : State) (f : World.Frame) (held : Bool) (pc : Nat)
    (xs ws : List Nat) (t : Storage.State) (p : Process) : Prop where
  env : p.env = {f with gas := p.env.gas}
  depth : p.journal.depth = j.depth
  ledger : p.journal.ledger = (patch (base j f held) f.owner t).ledger
  slots : project p.journal f.owner = t
  cpu : p.cpu = ⟨pc,xs,payload ws⟩

structure Ready (j : State) (f : World.Frame) (held : Bool) : Prop where
  free : j.ledger.state.transient f.owner 0 = 0
  writable : held = true → f.readOnly = false
  gated : held = true → Gate.Screened (j.ledger.code f.owner)

/-- The exact instruction site that materialized a DSL request. The proof
    of `site` checks the actual memory slice, stack, and opcode bytes. -/
structure Sent (j : State) (f : World.Frame) (held : Bool) (obs : List Observation)
    (req : Request) (p : Process) (target : Address) : Prop where
  view : req.method.view = true
  inputs : req.method.accepts req.args = true
  outputs : req.method.outputs = [.scalar .uint]
  address : req.target = target.val
  owner : p.env.owner = f.owner
  depth : p.journal.depth = j.depth
  images : p.journal.ledger.code = j.ledger.code
  seen : p.observations = obs
  paid : StaticRead.fee p target ≤ p.env.gas
  site : ∃ rest, StaticRead.Site p target (calldata req) rest 28
  state : if held then Gate.locked p.journal f.owner else p.journal.ledger = j.ledger
  others : ∀ token, token ≠ f.owner →
    p.journal.ledger.state.current token = j.ledger.state.current token
  gates : ∀ token, token ≠ f.owner →
    p.journal.ledger.state.transient token 0 = j.ledger.state.transient token 0

def decode (e : Exit) : Reply :=
  if e.success then
    if (Calls.data e).length = 32 then .returned [EVM.read 32 (Calls.data e)] else .malformed
  else .reverted

def visits (p : Process) (target : Address) (req : Request) (a : Outcome) : List Observation :=
  ⟨.staticCall,StaticRead.child p target (calldata req),a.exit,a.gasLeft⟩ :: a.observed

variable {σ : Type}

abbrev Postcondition (σ : Type) := Result σ → Storage.State → EVM.Bytes → Prop

inductive Handles (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ) :
    List Observation → DSL.Fixed.Flow (Result σ) → Option Outcome → Prop where
  | exhausted {obs prog} :
      Handles j f held Q obs prog (some ⟨j,.exception,0,obs⟩)
  | denied {obs gas} :
      Handles j f held Q obs .fail (some ⟨j,.reverted [],gas,obs⟩)
  | returned {obs res t k raw gas}
      (depth : k.depth = j.depth)
      (state : k.ledger = (patch j f.owner t).ledger)
      (ok : Q res t raw) :
      Handles j f held Q obs (.done res) (some ⟨k,.returned raw,gas,obs⟩)
  | deep {obs req resume out p target}
      (site : Sent j f held obs req p target) (full : j.depth+1 > 1024)
      (sub : Handles j f held Q obs (resume .reverted) out) :
      Handles j f held Q obs (.call req resume) out
  | unsupported {obs req resume p target}
      (site : Sent j f held obs req p target) (fits : j.depth+1 ≤ 1024)
      (missing : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = none) :
      Handles j f held Q obs (.call req resume) none
  | answered {obs req resume p target a out}
      (site : Sent j f held obs req p target) (fits : j.depth+1 ≤ 1024)
      (actual : run (StaticRead.entry p target) (StaticRead.child p target (calldata req)) = some a)
      (safe : held = true → (∃ dest, Gate.Installed (j.ledger.code f.owner) dest) →
        ∀ o ∈ visits p target req a, Gate.Blocked f.owner o)
      (sub : Handles j f held Q (obs ++ visits p target req a) (resume (decode a.exit)) out) :
      Handles j f held Q obs (.call req resume) out

variable {j : State} {f : World.Frame} {held : Bool} {Q : Postcondition σ}
  {obs : List Observation} {p : Process} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

theorem Handles.guarded {a : Outcome} (ok : Handles j f true Q obs prog (some a))
    (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (initial : ∀ o ∈ obs, Gate.Blocked f.owner o) :
    ∀ o ∈ a.observed, Gate.Blocked f.owner o := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied | returned =>
    cases h
    exact initial
  | deep _ _ _ ih => exact ih initial h
  | unsupported => contradiction
  | answered _ _ _ safe _ ih =>
    apply ih _ h
    intro o mem
    exact (List.mem_append.mp mem).elim (initial o) (safe rfl strict o)

theorem Handles.rejected (h : prog = .fail) (n : Nat) :
    Handles j f held Q p.observations prog (Gate.rejected j p n) := by
  subst prog
  unfold Gate.rejected
  split
  · exact .exhausted
  · exact .denied

theorem Point.owner (h : Point j f held pc xs ws t p) : p.env.owner = f.owner :=
  congrArg (·.owner) h.env

theorem Point.code (h : Point j f held pc xs ws t p) : image p = j.ledger.code f.codeAt := by
  have eq : p.env.codeAt = f.codeAt := congrArg (·.codeAt) h.env
  rw [image,h.ledger,eq]
  unfold base; split <;> rfl

theorem Point.input (h : Point j f held pc xs ws t p) : Pure.input p.env = Pure.input f := by
  rw [h.env]; rfl

theorem Point.ctx (h : Point j f held pc xs ws t p) : context p.journal p.env = context j f := by
  rw [h.env,context,h.ledger]
  unfold base; split <;> rfl

theorem Point.protected (h : Point j f held pc xs ws t p)
    (ready : Ready j f held) (busy : held = true) :
    Gate.locked p.journal p.env.owner ∧ Gate.Screened (p.journal.ledger.code p.env.owner) := by
  subst held
  rw [h.owner,Gate.locked,h.ledger]
  exact ⟨by simp [patch,base,writeTransient],ready.gated rfl⟩

/-- The query case of the invariant fixes the entire visible ledger.
    A query may yield control before any lock was taken. -/
def Staged (j : State) (held : Bool) (p : Process) : Prop :=
  held = false → p.journal.ledger = j.ledger

def At (j : State) (f : World.Frame) (held : Bool) (Q : Postcondition σ)
    (pc : Nat) (xs ws : List Nat) (t : Storage.State) (prog : DSL.Fixed.Flow (Result σ)) :=
  ∀ p, Point j f held pc xs ws t p → Staged j held p →
    Handles j f held Q p.observations prog (eval j p)

end FormalEVM.IR.Auto.FrameProof.Remote
