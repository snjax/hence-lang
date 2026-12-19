import FormalEVM.IR.Auto.ErrorABI
import FormalEVM.IR.Auto.Remote.Local
import FormalEVM.IR.Auto.Eventful
import FormalEVM.IR.Auto.Remote.TokenFold

/-! A mixed trace has two state parameters. The rollback snapshot is fixed
    throughout the parent frame. The other anchors the current local proof
    and is replaced by the actual foreign ledger after each accepted CALL. -/
namespace FormalEVM.IR.Auto.FrameProof.Remote.Sequence
open EVM World World.Execution DSL.Fixed
set_option maxHeartbeats 500000

inductive Kind where
  | read
  | move (mode : AbiCall.Ack)
  deriving Repr

def Kind.child (p : Process) (target : Address) (req : Request) : Kind → World.Frame
  | .read => StaticRead.child p target (calldata req)
  | .move _ => AbiCall.child p target (calldata req)

def Kind.entry (p : Process) (target : Address) : Kind → State
  | .read => StaticRead.entry p target
  | .move _ => AbiCall.entry p target

def Kind.visits (p : Process) (target : Address) (req : Request) (a : Outcome) :
    Kind → List Observation
  | .read => Remote.visits p target req a
  | .move _ => Token.visits p target req a

def Kind.reply (exit : Exit) : Kind → Reply
  | .read => decode exit
  | .move _ => Token.decode exit

/-- The local anchor is always in the released convention. It is never
    published during execution. Point reinstates the lock before entry. -/
def Kind.after (anchor : State) (f : World.Frame) (a : Outcome) : Kind → State
  | .read => anchor
  | .move _ => writeTransient {a.pending with depth := anchor.depth} f.owner 0 0

def Kind.site (p : Process) (target : Address) (req : Request) : Kind → Prop
  | .read => readOK req ∧ StaticRead.fee p target ≤ p.env.gas ∧
      ∃ rest, StaticRead.Site p target (calldata req) rest 28
  | .move mode => AbiCall.fee p target ≤ p.env.gas ∧
      ∃ pc d ret xs scratch, Token.Site p req mode pc d ret xs scratch

structure Sent (j : State) (f : World.Frame) (obs : List Observation)
    (req : Request) (p : Process) (target : Address) (kind : Kind) : Prop where
  address : req.target = target.val
  seen : p.observations = obs
  before : ∃ pc xs ws t, Point j f true pc xs ws t p ∧ t.logs = j.ledger.state.logs
  locked : Gate.locked p.journal p.env.owner
  site : kind.site p target req

variable {σ : Type}

abbrev reasonData := DSL.Fixed.Reason.encode

inductive Handles (entry : State) (f : World.Frame) (Q : Postcondition σ) :
    State → List Observation → DSL.Fixed.Flow (Result σ) → Option Outcome → Prop where
  | exhausted {j obs prog} :
      Handles entry f Q j obs prog (some ⟨entry,.exception,0,obs⟩)
  | denied {j obs gas} :
      Handles entry f Q j obs .fail (some ⟨entry,.reverted [],gas,obs⟩)
  | explained {j obs gas message} :
      Handles entry f Q j obs (.reason message) (some ⟨entry,.reverted (reasonData message),gas,obs⟩)
  | returned {raw : EVM.Bytes} {j obs} {res : Result σ} {t k gas}
      (depth : k.depth = j.depth)
      (state : k.ledger = (patch j f.owner t).ledger)
      (continuity : t.logs = j.ledger.state.logs ++ res.logs.map (Eventful.encodeLog f.owner.val))
      (ok : Q res t raw) :
      Handles entry f Q j obs (.done res) (some ⟨k,.returned raw,gas,obs⟩)
  | deep {j obs req resume out p target kind}
      (site : Sent j f obs req p target kind) (full : j.depth+1 > 1024)
      (sub : Handles entry f Q j obs (resume .reverted) out) :
      Handles entry f Q j obs (.call req resume) out
  | unsupported {j obs req resume p target kind}
      (site : Sent j f obs req p target kind) (fits : j.depth+1 ≤ 1024)
      (missing : run (kind.entry p target) (kind.child p target req) = none) :
      Handles entry f Q j obs (.call req resume) none
  | answered {j obs req resume p target kind a out}
      (site : Sent j f obs req p target kind) (fits : j.depth+1 ≤ 1024)
      (actual : run (kind.entry p target) (kind.child p target req) = some a)
      (safe : (∃ dest, Gate.Installed (j.ledger.code f.owner) dest) →
        ∀ o ∈ kind.visits p target req a, Gate.Blocked f.owner o)
      (sub : Handles entry f Q (kind.after j f a)
        (obs ++ kind.visits p target req a) (resume (kind.reply a.exit)) out) :
      Handles entry f Q j obs (.call req resume) out

variable {entry j : State} {f : World.Frame} {Q : Postcondition σ}
  {obs : List Observation} {p : Process} {pc : Nat} {xs ws : List Nat}
  {t : Storage.State} {prog : DSL.Fixed.Flow (Result σ)}

theorem Handles.guarded {a : Outcome} (ok : Handles entry f Q j obs prog (some a))
    (strict : ∃ dest, Gate.Installed (j.ledger.code f.owner) dest)
    (initial : ∀ o ∈ obs, Gate.Blocked f.owner o) :
    ∀ o ∈ a.observed, Gate.Blocked f.owner o := by
  generalize h : some a = out at ok
  induction ok with
  | exhausted | denied | explained | returned =>
    cases h
    exact initial
  | deep _ _ _ ih => exact ih strict initial h
  | unsupported => contradiction
  | @answered j _ _ _ p target kind a _ site _ ran safe _ ih =>
    have eq : (kind.after j f a).ledger.code = j.ledger.code := by
      cases kind
      · rfl
      · obtain ⟨_,_,_,_,pt,_⟩ := site.before
        have kept := (watchRun (protect := fun _ _ _ => True) (fun _ _ => trivial) rfl ran).2.2
        change a.pending.ledger.code = p.journal.ledger.code at kept
        change a.pending.ledger.code = _
        rw [kept,pt.ledger]
        rfl
    apply ih (by rw [eq]; exact strict) _ h
    intro o mem
    exact (List.mem_append.mp mem).elim (initial o) (safe strict o)

theorem Handles.rejected (h : prog = .fail) (n : Nat) :
    Handles entry f Q j p.observations prog (Gate.rejected entry p n) := by
  subst prog
  unfold Gate.rejected
  split
  · exact .exhausted
  · exact .denied

def transport (entry j : State) (f : World.Frame) (Q : Postcondition σ)
    (prog : DSL.Fixed.Flow (Result σ)) : Transport :=
  ⟨entry,fun obs out => Handles entry f Q j obs prog out,fun _ => .exhausted⟩

abbrev At (entry j : State) (f : World.Frame) (Q : Postcondition σ)
    (pc : Nat) (xs ws : List Nat) (t : Storage.State) (prog : DSL.Fixed.Flow (Result σ)) :=
  Through j f true (transport entry j f Q prog) pc xs ws t

end FormalEVM.IR.Auto.FrameProof.Remote.Sequence
