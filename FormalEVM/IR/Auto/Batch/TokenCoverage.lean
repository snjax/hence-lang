import FormalEVM.IR.Auto.Batch.Ordered
import FormalEVM.IR.Auto.Interfaces

/-! Derive the token catalog and the finite storage footprint from the source
prediction. Only the actual peer states, code and separation of their touched
slots are supplied by the caller. No postcondition on a child is assumed. -/
open FormalEVM in
theorem FormalEVM.IR.Auto.Batch.TokenPeer.Effects.append {xs ys : List DSL.Fixed.Header} {rt : EVM.Bytes}
    (l : IR.Auto.Batch.TokenPeer.Effects xs rt) (r : IR.Auto.Batch.TokenPeer.Effects ys rt) :
    IR.Auto.Batch.TokenPeer.Effects (xs ++ ys) rt := by
  intro h mem
  exact (List.mem_append.mp mem).elim (l h) (r h)

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Coverage FrameProof

variable {σ : Type} {rt : Bytes} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {encode : σ → List Nat} {ready : σ → Storage.State → Prop}
    {targets : σ → List Nat} {hs : List Header} {d : Endpoint σ}

/-- Read-only requests may use different certified providers. Every mutable
request, including those in continuations, must use the token catalog. -/
def TokenRoutes (hs : List Header) (targets : σ → List Nat) (ds : List (Endpoint σ)) :=
  Dependencies (fun a req => req.method.view = true ∨
    (req.target ∈ targets a ∧ req.method ∈ hs)) ds

theorem TokenRoutes.ofInterfaces (fixed : FixedPeers targets ds) (interfaces : Interfaces hs ds) :
    TokenRoutes hs targets ds :=
  fun d mem a c xs => (fixed.interfaces interfaces d mem a c xs).weaken (fun _ used => .inr used)

macro "verify_token_routes " table:ident " with " fields:ident " and " headers:ident
    " [" defs:ident,* "]" : tactic =>
  `(tactic| (
    unfold TokenRoutes
    verify_requests $table:ident with [$fields:ident, $headers:ident, and_true, true_and,
      List.nil_append, List.cons_append, $[$defs:ident],*]))

namespace Calls
open Token (Cell)

def listed (ns : List Nat) : Peers := fun token => token.val ∈ ns

/-- Both allowance directions use the caller of the token, i.e. the client
contract even if the initiating user is different. -/
def touched (owner : World.Address) (req : Request) : List Cell :=
  match req.args with
  | [dst,_] =>
    if req.method = TokenPeer.interface .transfer then [.balance owner.val, .balance dst]
    else if req.method = TokenPeer.interface .approve then [.allowance owner.val dst]
    else []
  | [src,dst,_] =>
    if req.method = TokenPeer.interface .transferFrom then
      [.balance src, .balance dst, .allowance src owner.val]
    else []
  | _ => []

def footprint (owner token : World.Address) (calls : List Request) : List Cell :=
  calls.flatMap fun req => if req.target = token.val then touched owner req else []

/-- Extra observers are optional, and never replace a cell touched by the code. -/
def scope (owner : World.Address) (calls : List Request) (extra : Keys) : Keys :=
  fun token k => k ∈ footprint owner token calls ∨ extra token k

/-- Separation is local to each peer. Two unrelated extra observers need not
be separated, and repeated accesses to the same key need no distinctness. -/
def Separated (ns : List Nat) (owner : World.Address) (calls : List Request) (extra : Keys) :=
  ∀ token, listed ns token → ∀ k ∈ footprint owner token calls,
    Token.Apart (scope owner calls extra token) k

private theorem coversTouched {owner : World.Address} {req : Request} {keys : Token.Scope}
    {m : Token.Method} {i : Input} {e : Storage.Env}
    (tag : req.method = TokenPeer.interface m) (write : req.method.view = false)
    (args : Token.arguments m i = req.args) (caller : e.caller = owner.val)
    (use : ∀ k ∈ touched owner req, keys k ∧ Token.Apart keys k) :
    Token.Covers keys i e m := by
  rw [tag] at write
  cases m <;> try (change true = false at write; contradiction)
  case transfer =>
    simp [touched,tag,←args,Token.arguments] at use
    rw [Token.Covers,caller]
    exact ⟨use.1.1,use.2.1,use.1.2,use.2.2⟩
  case transferFrom =>
    simp [touched,tag,←args,Token.arguments] at use
    rw [Token.Covers,caller]
    exact ⟨⟨use.1.1,use.2.1.1,use.1.2,use.2.1.2⟩,use.2.2⟩
  case approve =>
    have diff : TokenPeer.interface .approve ≠ TokenPeer.interface .transfer := by decide +kernel
    simp [touched,tag,←args,Token.arguments,diff] at use
    rw [Token.Covers,caller]
    exact use.2

private theorem predictedUses {α : Type} {P : Request → Prop} {flow : DSL.Fixed.Flow α}
    (used : flow.Requests P) : ∀ req ∈ Sends.predicted flow, P req := by
  induction flow with
  | call req resume ih =>
    intro r h
    rw [Sends.predicted,List.mem_cons] at h
    rcases h with rfl | h
    · exact used.1
    · exact ih _ (used.2 _) _ h
  | _ => simp [Sends.predicted]

theorem coveredPredictionFor (routes : TokenRoutes hs targets ds)
    (mem : d ∈ ds) (ordered : Sends.Ordered d) (a : σ) (c : DSL.Fixed.Context) (xs : List Nat)
    {owner : World.Address} {extra : Keys}
    (sep : Separated (targets a) owner (Sends.predicted (d.admit a c xs)) extra) :
    Covered hs (listed (targets a)) (scope owner (Sends.predicted (d.admit a c xs)) extra)
      owner (Sends.predicted (d.admit a c xs)) := by
  intro req called
  have write := (ordered a c xs).mutableRequests req called
  obtain ⟨address,method⟩ := (predictedUses (routes d mem a c xs) req called).resolve_left
    (by simp [write])
  refine ⟨method,write,?_⟩
  intro token eq
  have peer : listed (targets a) token := by unfold listed; rw [←eq]; exact address
  refine ⟨peer,?_⟩
  intro m _ tag i e args caller
  apply coversTouched tag write args caller
  intro k use
  have key : k ∈ footprint owner token (Sends.predicted (d.admit a c xs)) :=
    List.mem_flatMap.mpr ⟨req,called,by simpa only [eq,ite_true] using use⟩
  exact ⟨.inl key,sep token peer k key⟩

theorem coveredPrediction (fixed : FixedPeers targets ds) (interfaces : Interfaces hs ds)
    (mem : d ∈ ds) (ordered : Sends.Ordered d) (a : σ) (c : DSL.Fixed.Context) (xs : List Nat)
    {owner : World.Address} {extra : Keys}
    (sep : Separated (targets a) owner (Sends.predicted (d.admit a c xs)) extra) :
    Covered hs (listed (targets a)) (scope owner (Sends.predicted (d.admit a c xs)) extra)
      owner (Sends.predicted (d.admit a c xs)) :=
  coveredPredictionFor (.ofInterfaces fixed interfaces) mem ordered a c xs sep

end Calls

/-- A uniform certificate for clients that can mix read-only endpoints with
ordered payments. Zero, one and repeated calls use exactly the same rule. -/
def BoundTokenEffects (rt : Bytes) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (Group σ)) (encode : σ → List Nat) (ready : σ → Storage.State → Prop)
    (hs : List Header) (targets : σ → List Nat) : Prop :=
  ∀ d ∈ ds, NoSends d ∨
    (Sends.Claim (fun _ => True) ds d.header.name (Sends.inferred d) ∧
     ∀ ⦃j : State⦄ ⦃a⦄ ⦃f : World.Frame⦄ ⦃o b⦄, j.ledger.code f.codeAt = rt →
       f.codeAt = f.owner → ready a (project j f.owner) → StrictStep router ds groups encode j a f o b →
       Hit f d → o.exit.success = true →
       let calls := Sends.inferred d a (Surface.message j f) (Surface.params d.header (World.Pure.input f)) b
       let peers := Calls.listed (targets a)
       ∀ extra book, let keys := Calls.scope f.owner calls extra
         Calls.Ready peers keys f.owner j book →
         Calls.Separated (targets a) f.owner calls extra →
         Calls.Covered hs peers keys f.owner calls ∧
         ∃ anchor t final, Calls.Path f anchor j [] (calls.map Sends.ack) ∧
           o.pending.ledger = (patch anchor f.owner t).ledger ∧
           Calls.Transfers peers keys f anchor final j [] calls book ∧
           Calls.Ready peers keys f.owner o.pending final ∧
           Calls.Net peers keys f.owner j o.pending calls)

theorem AllTokenEffects.boundFor (effects : AllTokenEffects rt router ds groups encode ready hs)
    (routes : TokenRoutes hs targets ds) :
    BoundTokenEffects rt router ds groups encode ready hs targets := by
  intro d mem
  rcases effects d mem with silent | ⟨ordered,claim,paid⟩
  · exact .inl silent
  refine .inr ⟨claim,?_⟩
  intro j a f o b image direct start step hit success calls peers extra book keys initial sep
  have covered := Calls.coveredPredictionFor routes mem ordered a
    (Surface.message j f) (Surface.params d.header (World.Pure.input f)) sep
  exact ⟨covered,paid image direct start step d mem rfl hit success peers keys book initial covered⟩

theorem AllTokenEffects.bound (effects : AllTokenEffects rt router ds groups encode ready hs)
    (fixed : FixedPeers targets ds) (interfaces : Interfaces hs ds) :
    BoundTokenEffects rt router ds groups encode ready hs targets :=
  effects.boundFor (.ofInterfaces fixed interfaces)

end FormalEVM.IR.Auto.Batch.Timed
