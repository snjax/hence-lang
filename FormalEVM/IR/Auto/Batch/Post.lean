import FormalEVM.DSL.Fixed.Post
import FormalEVM.IR.Auto.Batch.Property

/-! A per-method postcondition is checked once on the model. Its transport
uses the actual entry and exit states of the same strict EVM step as Total. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage

variable {σ : Type} {init rt : Bytes} {plan : Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv P : σ → Prop} {router : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {groups : List (Group σ)}
    {ready : σ → Storage.State → Prop} {name : String} {R : Post.Relation σ}

def Postcondition (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (name : String) (R : Post.Relation σ) : Prop :=
  ∀ ⦃j a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, ready a (project j f.owner) →
    StrictStep router ds groups encode j a f o b →
    ∀ d ∈ ds, d.header.name = name → Hit f d → o.exit.success = true →
      R a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) b

theorem Certified.post
    (certified : Certified init rt plan ctor encode inv router events ds groups ready)
    (methods : Post.Claim P ds name R) (pre : ∀ a s, ready a s → P a) :
    Postcondition router ds groups encode ready name R := by
  intro j a f o b start step d mem method hit success
  cases step.step with
  | abort failed _ => simp [failed] at success
  | @commit e member selected _ _ _ _ path _ _ _ =>
    have eq := certified.runtime.unique member mem (selected.symm.trans hit)
    subst e
    exact (methods.atMethod mem method a (Surface.message j f)
      (Surface.params d.header (World.Pure.input f)) (pre _ _ start) (canonical j f)).success path

end FormalEVM.IR.Auto.Batch.Timed
