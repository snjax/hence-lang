import FormalEVM.IR.Auto.Batch.PairGate

/-! Lift the host certificate for each implementation to the actual proxy
    ticket. The frame supplied here is already past any gate prefix. These
    statements concern the child chosen on entry to DELEGATECALL. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM World.Execution Coverage PairHistory Proof.Account.Proxy

attribute [local irreducible] World.Execution.run eval World.Execution.drive
set_option maxRecDepth 4500

variable {σ α β : Type} {left : Model α} {right : Model β} {m : Model σ}
  {d : Config} {host : Bytes} {j : State} {f : World.Frame} {o : Outcome}
  {live : LP.Scope} {entries : List PairScope.Key} {v : Bool} {a : σ} {z : Sum α β}

/-- All code checks refer to the selected implementation, while storage
    and callbacks remain tied to the proxy owner. -/
structure Model.AtRelay (m : Model σ) (d : Config) (j : State) (f : World.Frame)
    (live : LP.Scope) (a : σ) (implementation : World.Address) : Prop where
  chosen : (child d j f).codeAt = implementation
  image : (ticket d j f).entry.ledger.code (child d j f).codeAt = m.code
  native : World.Calls.precompile (child d j f).codeAt = false
  start : m.tracks live a (project (ticket d j f).entry (child d j f).owner)
  checked : m.Protected live (ticket d j f).entry (child d j f) a

def Selected (left : Model α) (right : Model β) (d : Config) (j : State)
    (f : World.Frame) (live : LP.Scope) : Sum α β → Prop
  | .inl a => left.AtRelay d j f live a d.first
  | .inr b => right.AtRelay d j f live b d.second

theorem Model.SafeHost.select (safe : m.SafeHost host)
    (installed : ServiceReplay.Installed host j f)
    (image : j.ledger.code (if v then d.second else d.first) = m.code)
    (native : World.Calls.precompile (if v then d.second else d.first) = false)
    (free : ¬Gate.locked j f.owner) (ok : apart entries = true)
    (keys : PairScope.keys m.ds m.r m.w f ⊆ entries)
    (bit : (project j f.owner).current tag = v.toNat)
    (pre : m.tracks (PairScope.scope entries) a (project j f.owner)) :
    m.AtRelay d j f (PairScope.scope entries) a (if v then d.second else d.first) := by
  obtain ⟨img,nat,unlocked,start⟩ := childEntry (d := d) (f := f) bit pre image native free
  have owner : (ticket d j f).entry.ledger.code (child d j f).owner = host := by
    rw [child_owner,← installed.direct]
    exact installed.image
  have scope : PairScope.keys m.ds m.r m.w (child d j f) ⊆ entries := by
    rw [m.keys_child]; exact keys
  exact ⟨target bit,img,nat,start,safe owner img nat (fun _ => unlocked) ok scope start⟩

/-- Select by the physical version word in the owner's pre-state.
    The finite domain is shared by both ABIs. It covers all allowance
    slots involved in either version and excludes the version word. -/
def Relay (left : Model α) (right : Model β) (d : Config) (host : Bytes) : Prop :=
  ∀ {j : State} {f : World.Frame} {entries : List PairScope.Key} {z : Sum α β},
    ServiceReplay.Installed host j f →
    j.ledger.code d.first = left.code → j.ledger.code d.second = right.code →
    World.Calls.precompile d.first = false → World.Calls.precompile d.second = false →
    ¬Gate.locked j f.owner → apart entries = true → Supports left right entries f →
    Tracks left right (PairScope.scope entries) z (project j f.owner) →
    Selected left right d j f (PairScope.scope entries) z

theorem relay (earlier : left.SafeHost host) (later : right.SafeHost host) :
    Relay left right d host := by
  intro j f entries z installed first second one two free ok keys pre
  cases z with
  | inl a => exact earlier.select (d := d) (v := false) installed first one free ok keys.1 pre.1 pre.2
  | inr b => exact later.select (d := d) (v := true) installed second two free ok keys.2 pre.1 pre.2

/-- The unselected implementation need not be supported by this world. -/
def RequestsAt (left : Model α) (right : Model β) (d : Config) (j : State)
    (f : World.Frame) : Sum α β → Prop
  | .inl a => SupportedAt left.ds (groups left.gs left.r left.w) (ticket d j f).entry a (child d j f)
  | .inr b => SupportedAt right.ds (groups right.gs right.r right.w) (ticket d j f).entry b (child d j f)

theorem Selected.existsReceipt (h : Selected left right d j f live z)
    (support : RequestsAt left right d j f z) :
    ∃ o, World.Execution.run (ticket d j f).entry (child d j f) = some o := by
  cases z <;> exact h.checked.1 support

theorem Selected.unchanged (h : Selected left right d j f live z)
    (ran : World.Execution.run (ticket d j f).entry (child d j f) = some o) :
    (project o.pending f.owner).current tag = (project j f.owner).current tag := by
  have kept : (project o.pending (child d j f).owner).current tag =
      (project (ticket d j f).entry (child d j f).owner).current tag := by
    cases z <;> exact (h.checked.2 o ran).choose_spec.2.2
  rw [child_owner] at kept
  exact kept.trans (congrFun (starts d j f) tag)

end FormalEVM.IR.Auto.Batch.PairProxy
