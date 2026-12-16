import FormalEVM.IR.Auto.Batch.Catalog
import FormalEVM.IR.Auto.Remote.Scanned

/-! Link heterogeneous peers by constructor position. A role specifies exactly
which headers this client can send to the address in that position. -/
namespace FormalEVM.DSL.Fixed

/-- No Cartesian product between peer addresses and methods. -/
def Routed : List (List Header) → List Nat → Request → Prop
  | hs :: roles, a :: targets, r =>
    (r.target = a ∧ r.method ∈ hs) ∨ Routed roles targets r
  | _, _, _ => False

def Routes {σ : Type} (roles : List (List Header)) (targets : σ → List Nat)
    (ds : List (Endpoint σ)) :=
  Dependencies (fun a => Routed roles (targets a)) ds

macro "verify_routes " table:ident " with " fields:ident " and " roles:ident
    " [" calls:ident,* "]" : tactic =>
  `(tactic| (unfold Routes
             verify_requests $table:ident with
               [$fields:ident, $roles:ident, Routed, and_true, true_and, and_false, false_and,
                $[$calls:ident],*]))

end FormalEVM.DSL.Fixed

namespace FormalEVM.IR.Auto.FrameProof.Remote
open EVM DSL.Fixed

/-- No truncation, missing rows, extra rows or precompile addresses. Compare
against the map *after* the client is installed. -/
def pins (images : Images) : List Nat → List Bytes → Bool
  | [], [] => true
  | a :: ns, c :: cs => registered images [c] [a] && pins images ns cs
  | _, _ => false

/-- Scan complete leaf images without a path limit. For other images, retain
the bounded analysis, which can exclude calls unreachable through a role. -/
def checks : List (List Header) → List Bytes → Bool
  | [], [] => true
  | hs :: rs, c :: cs =>
    (World.Execution.Coverage.localOnly c || Local.checkMethods hs c) && checks rs cs
  | _, _ => false

def Supplies : List (List Header) → List Bytes → Prop
  | [], [] => True
  | hs :: rs, c :: cs => Local.Serves hs c ∧ Supplies rs cs
  | _, _ => False

theorem suppliesOfChecks {roles : List (List Header)} {codes : List Bytes}
    (ok : checks roles codes = true) : Supplies roles codes := by
  induction codes generalizing roles with
  | nil => cases roles <;> simp_all [checks, Supplies]
  | cons c cs ih =>
    cases roles with
    | nil => contradiction
    | cons hs rs =>
      obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
      refine ⟨?_, ih tail⟩
      rcases (Bool.or_eq_true _ _).mp head with scanned | selected
      · exact Local.servesAll (TotalImage.scanned scanned)
      · exact Local.serves selected

theorem servesRouted {roles : List (List Header)} {images : Images} {ns : List Nat}
    {codes : List Bytes} {caller : World.Address} {req : Request}
    (ok : Supplies roles codes) (loaded : pins images ns codes = true)
    (used : Routed roles ns req) : Supported images caller req := by
  induction codes generalizing roles ns with
  | nil =>
    cases roles <;> cases ns <;> contradiction
  | cons c cs ih =>
    cases roles with
    | nil => contradiction
    | cons hs rs =>
      cases ns with
      | nil => contradiction
      | cons a ns =>
        have ⟨head,tail⟩ := (show Local.Serves hs c ∧ Supplies rs cs from ok)
        obtain ⟨here,rest⟩ := (Bool.and_eq_true _ _).mp loaded
        rcases used with ⟨addr,h⟩ | later
        · exact Local.registeredMethods (methods := hs)
            (fun _ m => by cases List.mem_singleton.mp m; exact head)
            here (List.mem_singleton.mpr addr) h
        · exact ih tail rest later

end FormalEVM.IR.Auto.FrameProof.Remote

namespace FormalEVM.IR.Auto.Batch.Timed
open EVM DSL.Fixed FrameProof Coverage

/-- A single check of each runtime discharges coverage of all future requests
on that route, including every reply continuation. Reverts remain possible. -/
theorem Certified.totalWithRoles {σ : Type} {init rt : Bytes} {plan : Plan}
    {ctor : Constructor σ} {encode targets : σ → List Nat} {inv : σ → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {ready : σ → Storage.State → Prop}
    {roles : List (List Header)} {codes : List Bytes}
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (ok : Remote.Supplies roles codes) :
    TotalWithChecks (fun images ns => Remote.pins images ns codes = true)
      init rt plan ctor encode inv router ds groups ready targets := by
  apply v.totalWithChecks fixed
  intro addr z images calls installed
  apply SupportedSeries.ofDependencies routes
  intro i mem j s online same req used
  exact Remote.servesRouted ok installed (online.2.2 ▸ used)

end FormalEVM.IR.Auto.Batch.Timed
