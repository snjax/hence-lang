import FormalEVM.IR.Auto.Remote.Local.Selectors

/-! Check the peer implementations once. At deployment, only the addresses
chosen by the constructor and the runtime bytes installed there remain to
be checked. A modeled call may still revert or return arbitrary data. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM DSL.Fixed FrameProof Coverage

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {methods : List Header} {codes : List Bytes}

abbrev TotalWithCatalog (init rt : Bytes) (plan : Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (ready : σ → Storage.State → Prop)
    (targets : σ → List Nat) (codes : List Bytes) :=
  TotalWithChecks (fun images ns => Remote.registered images codes ns = true)
    init rt plan ctor encode inv router ds groups ready targets

theorem Certified.totalWithCatalog
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (targetsProof : FixedPeers targets ds) (methodsProof : Interfaces methods ds)
    (serves : ∀ code ∈ codes, Remote.Local.Serves methods code) :
    TotalWithCatalog init rt plan ctor encode inv router ds groups ready targets codes := by
  intro r data code s fee peers op calls deployed native direct installed
  exact certified.totalWithInterfaces targetsProof methodsProof peers op calls deployed native direct
    fun a invoked => Remote.Local.registeredMethods serves (installed a invoked)

end FormalEVM.IR.Auto.Batch.Timed
