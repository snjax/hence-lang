import FormalEVM.IR.Auto.Batch.JournalDirect
import FormalEVM.IR.Auto.Batch.RoleNetwork

/-! Derive ABI coverage of a provider from checked dispatch and roles.
    Headers include argument widths, outputs and mutability. Matching the
    deployed image covers every route to it, even via an aliased address. -/
namespace FormalEVM.IR.Auto.Batch.JournalReplay
open World World.Execution ProjectReplay FrameProof
open ServiceReplay hiding Header
open DSL.Fixed (Header)

def allows (hs : List Header) (f : Frame) :=
  ∃ h ∈ hs, Leaf.matchesHeader h f = true

/-- All roles that can reach this image must fit the same catalog.
    No assumption is made about selectors on unrelated images. -/
def fits (image : Bytes) (hs : List Header) : List (List Header) → List Bytes → Bool
  | [], [] => true
  | role :: roles, c :: codes =>
    (!decide (c = image) || role.all fun h => decide (h ∈ hs)) && fits image hs roles codes
  | _, _ => false

def localABI (image : Bytes) (hs : List Header) : Remote.EffectLaw :=
  fun _ _ j f o => o.observed = [] ∧ (j.ledger.code f.codeAt = image → allows hs f)

variable {image : Bytes} {hs : List Header} {roles : List (List Header)} {codes : List Bytes}
    {token : Address} {images : Remote.Images} {caller : Address}

theorem fits.services (fit : fits image hs roles codes = true)
    (quiet : Remote.Services Remote.quiet roles codes) :
    Remote.Services (localABI image hs) roles codes := by
  induction codes generalizing roles with
  | nil => cases roles <;> exact quiet
  | cons c cs ih =>
    cases roles with
    | nil => exact quiet
    | cons role rs =>
      obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp fit
      obtain ⟨service,more⟩ := (show Remote.Service Remote.quiet role c ∧ Remote.Services Remote.quiet rs cs from quiet)
      refine ⟨?_,ih rest more⟩
      intro net addr req j f o mem child native loaded valid ran
      refine ⟨(service mem child native loaded valid ran).2,?_⟩
      rw [child.imagesEq,loaded]
      rintro rfl
      simp only [decide_true,Bool.not_true,Bool.false_or,List.all_eq_true,decide_eq_true_eq] at here
      obtain ⟨zero,size,sig,_,args⟩ := Leaf.decode child rfl valid
      exact ⟨_,here _ mem,decide_eq_true ⟨zero,size,sig,args⟩⟩

def checkedFrame (token : Address) (hs : List Header) (f : Frame) :=
  f.owner = token → allows hs f

private theorem delivered {front last : List Observation}
    (d : Remote.Delivered (localABI image hs) images caller front last)
    (loaded : images token = image)
    (start : ∀ x ∈ front, checkedFrame token hs x.frame) :
    ∀ x ∈ last, checkedFrame token hs x.frame := by
  induction d with
  | done => exact start
  | answered child _ _ response _ ih =>
    apply ih
    intro x m
    rcases List.mem_append.mp m with before | inside
    · exact start x before
    simp only [Remote.segment,response.1,List.mem_singleton] at inside
    subst x
    intro owner
    apply response.2
    rw [child.imagesEq,child.direct,owner,loaded]

variable {σ : Type} {init rt : Bytes} {plan : Timed.Plan} {ctor : DSL.Fixed.Constructor σ}
    {encode targets : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan}
    {ds : List (DSL.Fixed.Endpoint σ)} {groups : List (IR.Auto.Coverage.Group σ)}
    {pre : σ → EVM.Storage.State → Prop} {peers : Images} {txs : List Transaction}
    {roots : List Root}

private theorem nested {a b z : σ} {entry final : State} {calls : List Invocation}
    {rs : List Outcome} {client : Address}
    (steps : Explains (Across client rt pre images ds encode a)
      (MixedStep client router ds groups encode (localABI image hs)) calls entry z rs final b)
    (loaded : images token = image) :
    ∀ o ∈ rs, ∀ x ∈ o.observed, checkedFrame token hs x.frame := by
  induction steps with
  | nil => simp
  | cons _ live _ proof _ ih =>
    intro o m
    rcases List.mem_cons.mp m with rfl | later
    · unfold MixedStep at proof
      split at proof
      · exact delivered proof.2 (live.2.1.symm ▸ loaded) (by simp)
      · simp only [proof.2.1,List.not_mem_nil,false_implies,implies_true]
    exact ih _ later

/-- Stricter only at the provider's own direct entry point. All other
roots retain the caller's original admission policy. -/
def requestsWithABI (roots : List Root) (token : Address) (hs : List Header)
    (a : Deployment) (xs : List Request) : Bool :=
  tagged roots a xs && xs.all fun i =>
    i.frame.owner != token || hs.any fun h => Leaf.matchesHeader h i.frame

def Within (dep : Option Deployment) (roots : List Root) (token : Address) (hs : List Header) :=
  ∀ a, dep = some a → ∀ xs, requestsWithABI roots token hs a xs = true →
    ∀ qs k, driveJournal a.entry xs = some (qs,k) → ∀ f ∈ visits qs, checkedFrame token hs f

/-- Discharge coverage of the entire journal from the role certificate. -/
theorem within {Scope : Type} {c : Leaf.Catalog Scope}
    (mixed : MixedFromActivation init rt plan ctor encode inv router ds groups pre targets codes
      (localABI c.profile.code hs) peers txs roots)
    (present : installed init rt peers txs token c = true) :
    Within (deploy ((init,rt)::peers) txs roots) roots token hs := by
  obtain ⟨d,s,fee,_,found,created,_,_,all⟩ := mixed
  simp only [installed,found,Option.any_some,decide_eq_true_eq] at present
  intro a deployed xs ok qs k played
  simp only [deploy,bind,Option.bind,pure,Pure.pure,found,created] at deployed
  split at deployed <;> try contradiction
  split at deployed <;> try contradiction
  cases Option.some.inj deployed
  let entry := Creation.activate d.request.addr rt s d.peers {}
  have total : TotalSeries (Allowed roots d.request.addr) entry (checkedFrame token hs) := by
    intro calls fit
    obtain ⟨rs,last,_,ran,steps,_⟩ := all {} calls fit
    exact ⟨rs,last,ran,nested steps ((Creation.others present.1).1.trans present.2.2)⟩
  obtain ⟨direct,extra⟩ := Bool.and_eq_true_iff.mp ok
  have admitted : requests roots d.request.addr xs = true := direct
  obtain ⟨_,_,ran,children⟩ := total.journal (requests.sound admitted)
  cases Option.some.inj (ran.symm.trans played)
  intro f m
  obtain ⟨q,member,atFrame⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp atFrame with rfl | below
  · have seen : (q.frame,q.keep) ∈ qs.map (fun v => (v.frame,v.keep)) :=
      List.mem_map.mpr ⟨q,member,rfl⟩
    rw [ServiceRoots.journalOrder played] at seen
    obtain ⟨i,mem,eq⟩ := List.mem_map.mp seen
    rw [← show i.frame = q.frame from congrArg Prod.fst eq]
    intro owner
    have hit := List.all_eq_true.mp extra i mem
    simpa only [allows,owner,bne_self_eq_false,Bool.false_or,List.any_eq_true] using hit
  · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp below
    exact children q member x mem

end FormalEVM.IR.Auto.Batch.JournalReplay
