import FormalEVM.IR.Auto.Registry

/-! A peer can contain unrelated functions outside the supported fragment.
Check only entry points that are reachable through the verified DSL. -/
namespace FormalEVM.DSL.Fixed

theorem Flow.Requests.both {α : Type} {m : Flow α} {p q : Request → Prop}
    (left : m.Requests p) (right : m.Requests q) :
    m.Requests (fun r => p r ∧ q r) := by
  induction m with
  | call _ _ ih => exact ⟨⟨left.1,right.1⟩,fun r => ih r (left.2 r) (right.2 r)⟩
  | _ => trivial

def Interfaces {σ : Type} (methods : List Header) (ds : List (Endpoint σ)) :=
  Dependencies (fun _ req => req.method ∈ methods) ds

/-- Check addresses and methods during a single traversal of all possible
request continuations. Retain the separate projections for existing users. -/
theorem interfacesOf {σ : Type} {targets : σ → List Nat}
    {methods : List Header} {ds : List (Endpoint σ)}
    (covers : Dependencies (fun a req => req.target ∈ targets a ∧ req.method ∈ methods) ds)
    (stable : ∀ initial, Invariant (fun z => targets z = targets initial) ds) :
    FixedPeers targets ds ∧ Interfaces methods ds :=
  ⟨⟨fun d h a c xs => (covers d h a c xs).weaken (fun _ used => used.1),stable⟩,
   fun d h a c xs => (covers d h a c xs).weaken (fun _ used => used.2)⟩

macro "verify_interfaces " table:ident " with " fields:ident " and " methods:ident
    " [" calls:ident,* "]" " [" writes:ident,* "]" : tactic =>
  `(tactic| (
    apply interfacesOf
    · verify_requests $table:ident with
        [$fields:ident, $methods:ident, and_true, true_and, $[$calls:ident],*]
    · intro initial
      verify_preservation $table:ident with [$fields:ident, List.cons.injEq, $[$writes:ident],*]))

theorem FixedPeers.interfaces {σ : Type} {targets : σ → List Nat}
    {methods : List Header} {ds : List (Endpoint σ)}
    (check : FixedPeers targets ds) (uses : Interfaces methods ds) :
    Dependencies (fun a req => req.target ∈ targets a ∧ req.method ∈ methods) ds :=
  fun d mem a c xs => (check.uses d mem a c xs).both (uses d mem a c xs)

end FormalEVM.DSL.Fixed

namespace FormalEVM.IR.Auto
open EVM DSL.Fixed FrameProof

/-- Partial interface certificates still quantify over every gas budget,
state and argument list. The caller cannot select a different entry point. -/
def FrameProof.Remote.InterfacesOn (methods : List Header) (images : Remote.Images)
    (ns : List Nat) : Prop :=
  ∀ ⦃caller req⦄, req.target ∈ ns → req.method ∈ methods → Remote.Supported images caller req

theorem FrameProof.Remote.RegistryOn.interfaces {images : Remote.Images} {ns : List Nat}
    (reg : Remote.RegistryOn images ns) (methods : List Header) :
    Remote.InterfacesOn methods images ns := by
  intro caller req target _
  exact reg.supported target

theorem Batch.Timed.Certified.totalWithInterfaces {σ : Type} {init rt : Bytes} {plan : Batch.Timed.Plan}
    {ctor : Constructor σ} {encode : σ → List Nat} {inv : σ → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Coverage.Group σ)} {ready : σ → Storage.State → Prop}
    {targets : σ → List Nat} {methods : List Header}
    (v : Batch.Timed.Certified init rt plan ctor encode inv router events ds groups ready)
    (check : FixedPeers targets ds) (uses : Interfaces methods ds) :
    Batch.Timed.TotalWithChecks (Remote.InterfacesOn methods)
      init rt plan ctor encode inv router ds groups ready targets := by
  apply v.totalWithChecks check
  intro addr z images calls registry
  apply Coverage.SupportedSeries.ofDependencies (check.interfaces uses)
  intro i mem j s online same req used
  exact registry (online.2.2 ▸ used.1) used.2

end FormalEVM.IR.Auto
