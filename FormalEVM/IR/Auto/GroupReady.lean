import FormalEVM.IR.Auto.Coverage

/-! Supply a common storage invariant to heterogeneous entry certificates.
The call context, ABI checks, gas and postconditions stay in their original
proof modes. Only the hypothesis about the projected storage changes. -/
namespace FormalEVM.IR.Auto.Coverage
open EVM DSL.Fixed FrameProof

variable {gated : Bool} {σ : Type} {c : Bytes} {p : Bucket.Plan} {ds : List (Endpoint σ)}
    {events : List Event} {encode : σ → List Nat} {gs : List (Group σ)}
    {d : Endpoint σ} {mode : Mode σ} {ready : σ → Storage.State → Prop}

def Mode.pre (encode : σ → List Nat) : Mode σ → σ → Storage.State → Prop
  | .getter fields => Surface.Represents fields
  | .write | .narrow => Fits encode
  | .query inv _ | .emit inv | .guarded inv | .acknowledged inv | .remote inv | .sequence inv =>
    Eventful.Ready inv encode

/-- Each method keeps its own result semantics, including the trace of
external calls. A new mode needs a corresponding case in both definitions. -/
def LinkedFrom (ready : σ → Storage.State → Prop)
    (c : Bytes) (p : Bucket.Plan) (encode : σ → List Nat) (events : List Event)
    (mode : Mode σ) (d : Endpoint σ) (gated : Bool := true) : Prop :=
  match mode with
  | .getter _ => Surface.View c p d ready gated
  | .query _ slots => Query.Linked c p ready slots d
  | .write => LinkedPost c p ready (Agrees encode) d
  | .emit _ => LinkedPost c p ready (Eventful.Agrees events encode) d
  | .narrow | .guarded _ => WidthGuard.Linked c p ready (Eventful.Agrees events encode) d
  | .acknowledged _ => WidthGuard.LinkedHeader c p ready (Eventful.WithReply events encode) d gated
  | .remote _ => Remote.Linked c p ready encode d
  | .sequence _ => Remote.Sequence.Linked c p ready encode d

/-- Check that the split into storage conditions and operational semantics
round-trips to the original certificate for every supported mode. -/
theorem linked_iff :
    Linked c p encode events mode d gated ↔ LinkedFrom (mode.pre encode) c p encode events mode d gated := by
  cases mode <;> rfl

theorem Linked.fromReady (cert : Linked c p encode events mode d gated)
    (supply : ∀ a s, ready a s → mode.pre encode a s) :
    LinkedFrom ready c p encode events mode d gated := by
  rw [linked_iff] at cert
  cases mode with
  | narrow | guarded _ =>
    obtain ⟨ts,faithful,run⟩ := cert
    exact ⟨ts,faithful,fun j f a h n tag rep => run j f a h n tag (supply _ _ rep)⟩
  | acknowledged _ =>
    obtain ⟨supported,ts,faithful,run⟩ := cert
    exact ⟨supported,ts,faithful,fun j f a h n tag rep => run j f a h n tag (supply _ _ rep)⟩
  | sequence _ =>
    exact ⟨cert.1,fun j f a h n gate tag rep => cert.2 j f a h n gate tag (supply _ _ rep)⟩
  | remote _ =>
    exact fun j f a h n gate tag rep => cert j f a h n gate tag (supply _ _ rep)
  | getter _ | query _ _ | write | emit _ =>
    exact fun j f a h n tag rep => cert j f a h n tag (supply _ _ rep)

def Supplied (ready : σ → Storage.State → Prop) (encode : σ → List Nat)
    (gs : List (Group σ)) : Prop :=
  ∀ g ∈ gs, ∀ a s, ready a s → g.mode.pre encode a s

theorem Supplied.nil : Supplied ready encode [] := by simp [Supplied]

theorem Supplied.cons {g : Group σ}
    (head : ∀ a s, ready a s → g.mode.pre encode a s)
    (tail : Supplied ready encode gs) : Supplied ready encode (g :: gs) := by
  intro h member
  rcases List.mem_cons.mp member with rfl | mem
  · exact head
  · exact tail h mem

/-- Use this also on a valid selector hit delivered by Dispatch. -/
theorem Proved.fromReady (proof : Proved c p encode events ds gs d gated)
    (supply : Supplied ready encode gs) :
    ∃ g ∈ gs, d ∈ pick ds g.indices ∧ LinkedFrom ready c p encode events g.mode d gated := by
  obtain ⟨g,mem,selected,cert⟩ := proof
  exact ⟨g,mem,selected,cert.fromReady (supply _ mem)⟩

theorem Complete.fromReady (cert : Complete c p encode events ds gs)
    (supply : Supplied ready encode gs) :
    ∀ d ∈ ds, ∃ g ∈ gs, d ∈ pick ds g.indices ∧ LinkedFrom ready c p encode events g.mode d :=
  fun d mem => (cert.covered d mem).fromReady supply

/-- Extract all conditions from a checked group list. The caller supplies
one tactic for a condition on a symbolic source state and storage. -/
macro "supply_groups " groups:ident " with " h:ident " => " discharge:tacticSeq : tactic =>
  `(tactic| (
    unfold $groups:ident
    repeat' first | refine Supplied.cons ?_ ?_ | exact Supplied.nil
    all_goals
      intro state store $h
      simp only [Mode.pre]
      ($discharge:tacticSeq)))

end FormalEVM.IR.Auto.Coverage
