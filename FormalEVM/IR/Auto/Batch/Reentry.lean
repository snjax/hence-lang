import FormalEVM.IR.Auto.Batch.PairNetwork
import FormalEVM.IR.Auto.Batch.PairRoles

namespace FormalEVM.IR.Auto
open EVM World.Execution DSL.Fixed FrameProof

variable {σ : Type} {guarded : Bool} {p : Bucket.Plan} {encode : σ → List Nat}
    {ds : List (Endpoint σ)} {a b : σ} {j : State} {f : World.Frame} {o : Outcome}

namespace Coverage
variable {gs : List (Group σ)}

/-- Attach a per-call assertion without changing the journal, including
    the entry state after opening a new transaction. -/
theorem withReentry {link : State → σ → Prop}
    {step : State → σ → World.Frame → Outcome → σ → Prop}
    {calls : List Invocation} {receipts : List Outcome} {final : State}
    (extract : ∀ {j a f o b}, step j a f o b → Reentry ds gs j f o)
    (path : Explains link step calls j a receipts final b) :
    Explains link (fun k x frame out y => step k x frame out y ∧ Reentry ds gs k frame out)
      calls j a receipts final b := by
  induction path with
  | nil h => exact .nil h
  | cons pre entry actual checked _ ih => exact .cons pre entry actual ⟨checked,extract checked⟩ ih

end Coverage

namespace Batch
open Coverage ServiceReplay
variable {events : List Event} {pairs : σ → Nat → Nat → Nat} {gs : List (Group σ)}

theorem PairHistory.ReceiptAt.reentry
    (h : PairHistory.ReceiptAt guarded p events encode pairs ds gs j a f o b) :
    Reentry ds gs j f o :=
  h.classified.reentry h.actual

namespace PairHistory

/-- On the domain of Total or WithRoles, the same executed series carries
    the DSL transitions and the callback guarantees, even on failure. -/
def Callbacks (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (guarded : Bool := true)
    (roles : Option ((σ → List Nat) × List Bytes) := none) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    let images := fun x => if x = request.addr then code else peers.code x
    (match roles with
     | none => SupportedSeries request.addr code (Ready live slots pairs safe) ds gs images calls
     | some (targets,tokens) =>
        ∀ a, Timed.invoke ctor request (decode plan.types.length data) = .done a →
          Remote.pins images (targets a) tokens = true) →
    ∃ a b receipts final, Timed.invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls (Creation.activate request.addr runtime s peers op) = some (receipts,final) ∧
      let linked := Linked request.addr images code (Ready live slots pairs safe)
      Explains (match roles with
        | none => linked
        | some (targets,_) => fun t z => linked t z ∧ targets z = targets a)
        (fun k x frame out y =>
          ReceiptAt guarded p events slots pairs ds (groups gs r w) k x frame out y ∧
          Reentry ds (groups gs r w) k frame out)
        calls (Creation.activate request.addr runtime s peers op) a receipts final b

theorem Total.reentry {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {r w : List Nat}
    (h : Total boot code plan ctor encode pairs safe p events ds gs r w guarded) :
    Callbacks boot code plan ctor encode pairs safe p events ds gs r w guarded := by
  intro request data runtime s fee peers op calls live deployed native direct sep scope images world
  obtain ⟨_,_,_,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    h peers op calls live deployed native direct sep scope world
  exact ⟨a,b,receipts,final,source,ran,withReentry ReceiptAt.reentry path⟩

abbrev RoleCallbacks (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (Group σ)) (r w : List Nat) (targets : σ → List Nat) (tokens : List Bytes) :=
  Callbacks boot code plan ctor slots pairs safe p events ds gs r w true (some (targets,tokens))

theorem WithRoles.reentry {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {safe : σ → Prop} {r w : List Nat} {targets : σ → List Nat} {tokens : List Bytes}
    (h : WithRoles boot code plan ctor encode pairs safe p events ds gs r w targets tokens) :
    RoleCallbacks boot code plan ctor encode pairs safe p events ds gs r w targets tokens := by
  intro request data runtime s fee peers op calls live deployed native direct sep scope images pins
  obtain ⟨_,_,_,a,b,receipts,final,source,_,_,_,ran,path,_⟩ :=
    h peers op calls live deployed native direct sep scope pins
  exact ⟨a,b,receipts,final,source,ran,withReentry ReceiptAt.reentry path⟩

end PairHistory

end Batch
end FormalEVM.IR.Auto
