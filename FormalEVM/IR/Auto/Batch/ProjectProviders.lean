import FormalEVM.IR.Auto.Batch.ProjectContinuation

/-! Keep each unchanged provider's DSL history across a client image change.
    Both sides consume the very journals of the client continuation. We
    collect the provider's visits before choosing one scope, so a key first
    used by the new client has a checked value from provider creation. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed DSL.Fixed
attribute [local irreducible] World.Execution.run Creation.run step driveJournal

variable {init rt next boot code : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {a b : Audit} {σ : Type} {guarded : Bool}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x : Address}

theorem Certified.attach (prior : Certified init rt peers roles txs a)
    (rule : Applies init rt peers roles txs b) :
    Certified init rt peers roles txs (combine a b) := by
  obtain ⟨d,s,fee,found,made,ready,any⟩ := prior
  refine ⟨d,s,fee,found,made,ready,?_⟩
  intro xs admit
  obtain ⟨qs,k,ran,order,images,seen,all,proof⟩ := any xs admit
  exact ⟨qs,k,ran,order,images,seen,all,proof,rule found made ready
    ⟨d.request,d.tx.input,rfl,rfl,made,rfl⟩ ((ready.decides xs).mp admit) ran⟩

namespace Provider
open ServiceRoots

private def visits (guarded : Bool) : Interface (List Frame) where
  valid _ := True
  allowed fs j f := PairNetwork.gate guarded j f ∧ f ∈ fs
  result _ _ _ _ := True

private def capture (guarded : Bool) : Checks (visits guarded) where
  scope := id
  separate _ := true
  admit fs j f := (guarded || j.ledger.state.transient f.owner 0 == 0) && decide (f ∈ fs)
  valid _ := trivial
  allowed := by
    intro fs j f h
    obtain ⟨g,mem⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,of_decide_eq_true mem⟩
    intro off busy
    simp [off] at g
    exact busy g

private def Segment (guarded : Bool) (x : Address) (code : Bytes) (j : State)
    (qs : List RecordedCall) (k : State) :=
  ∃ calls last, Projection.Extracts x qs calls ∧
    Recorded code x ((visits guarded).allowed (Checks.footprint x qs)) (project j x) calls last ∧
    k.ledger.state.current x = last.current

private theorem segment {j k : State} {net : List Bundle.Item} {item : Bundle.Item} {xs qs}
    (installed : Bundle.Installed net j)
    (linked : ∀ d ∈ net, ServiceNetwork d net j Coverage.Ordinary)
    (member : item ∈ net) (image : item.image = code) (post : item.post = project j item.target)
    (fresh : guarded = false → Unlocked.check [item] j = true)
    (fit : Admits net (fun _ _ => True) Coverage.Ordinary j xs)
    (ran : driveJournal j xs = some (qs,k)) :
    k.ledger.code = j.ledger.code ∧ Segment guarded item.target code j qs k := by
  have subset : [item] ⊆ net := by simpa using member
  let c := capture guarded
  let rule : c.DomainRule := ⟨PairNetwork.gate guarded,fun mem h => ⟨h,mem⟩⟩
  have domain := (Unlocked.inputs installed subset fresh fit).mapDomain
    (after := c.ReachableDomain rule [item]) (fun _ _ h _ _ node own off => h off node own)
  obtain ⟨rs,z,played,_,images,_,_,ok⟩ := c.universal rule installed linked subset
    (by intros; exact fun _ _ _ _ _ => trivial) domain
  cases Option.some.inj (played.symm.trans ran)
  obtain ⟨calls,last,ex,record,_,same⟩ := (ok (fun _ _ => trivial)).2.2 item (.head _)
  rw [image,post] at record
  exact ⟨images,calls,last,ex,record,same⟩

private theorem includeVisits {fs all : List Frame} {s t calls}
    (record : Recorded code x ((visits guarded).allowed fs) s calls t)
    (inside : fs ⊆ all) :
    Recorded code x (fun j f => PairNetwork.gate guarded j f ∧
      PairHistory.Covers ds r w (PairScope.scope (PairNetwork.keys ds r w all)) f) s calls t := by
  induction record with
  | nil => exact .nil
  | cons own img ok same ran _ ih =>
    exact .cons own img ⟨ok.1,PairNetwork.includes (inside ok.2)⟩ same ran ih

def frames (txs : List Transaction) (x : Address) (qs rs : List RecordedCall) :=
  Bootstrap.before x txs ++ (Checks.footprint x qs ++ Checks.footprint x rs)

def keys (txs : List Transaction) (x : Address) (ds : List (Endpoint σ)) (r w : List Nat)
    (qs rs : List RecordedCall) := PairNetwork.keys ds r w (frames txs x qs rs)

def path (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (IR.Auto.Coverage.Group σ)) (r w : List Nat) (guarded : Bool) (live : LP.Scope) :=
  PairNetwork.Path (PairHistory.Ready live slots pairs safe)
    (fun q a b => PairHistory.ReceiptAt guarded p events slots pairs ds
      (PairHistory.groups gs r w) q.entry a q.frame q.receipt b)

/-- A shared provider state at the migration boundary, including the
    original constructor and all direct operations before the client CREATE.
    The two projections retain the discard bits and the actual messages. -/
def Chain (txs : List Transaction) (x : Address) (boot code : Bytes) (p0 : Timed.Plan)
    (ctor : Constructor σ) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (IR.Auto.Coverage.Group σ)) (r w : List Nat) (guarded : Bool)
    (qs rs : List RecordedCall) (k start final : State) :=
  let live := PairScope.scope (keys txs x ds r w qs rs)
  let follows := path slots pairs safe p events ds gs r w guarded live
  LP.Separate live ∧
  ∃ req : Creation.Request, ∃ data st fee, ∃ head : List RecordedCall, ∃ before after a b z,
    req.addr = x ∧ Creation.run (boot ++ data) req = .created code st fee ∧
    invoke ctor req (decode p0.types.length data) = .done a ∧
    Exact (slots a) st ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
    head.map RecordedCall.frame = Bootstrap.before x txs ∧
    Projection.Extracts x qs before ∧ Projection.Extracts x rs after ∧
    follows a (head ++ before) b ∧ History ds a b ∧
    PairHistory.Ready live slots pairs safe b (project k x) ∧
    PairHistory.Ready live slots pairs safe b (project start x) ∧
    follows b after z ∧ History ds a z ∧
    PairHistory.Ready live slots pairs safe z (project final x)

private theorem chain {j k start final : State} {qs rs : List RecordedCall}
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (origin : Bootstrap.Origin boot code x (Bootstrap.before x txs) (j.ledger.state.current x))
    (prior : Segment guarded x code j qs k)
    (same : start.ledger.state.current x = k.ledger.state.current x)
    (later : Segment guarded x code start rs final)
    (sep : LP.Separate (PairScope.scope (keys txs x ds r w qs rs))) :
    Chain txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded qs rs k start final := by
  let fs := Bootstrap.before x txs
  let live := PairScope.scope (keys txs x ds r w qs rs)
  let d := peer j ⟨x,code,none⟩
  obtain ⟨before,mid,ex,record,slot⟩ := prior
  obtain ⟨after,last,ex',record',slot'⟩ := later
  have rule := Bootstrap.liftRule (item := d) origin rfl (fun _ h => PairNetwork.rule cert policy h)
  obtain ⟨src,head,stored,addr,image,framesEq,endEq,req,data,a,b,reqAddr,initEq,made,
      source,exactSlots,good,zero,past,bReady,history⟩ :=
    rule live ⟨sep,Bootstrap.covered fs _⟩ before mid
      (includeVisits (all := frames txs x qs rs) record
        (fun _ h => List.mem_append_right _ (List.mem_append_left _ h)))
  have ready : PairHistory.Ready live slots pairs safe b (project k x) := bReady.same (slot.trans endEq)
  have carry : PairHistory.Ready live slots pairs safe b (project start x) := ready.same same
  obtain ⟨z,future,zReady,all⟩ := PairNetwork.audit cert policy sep
    (includeVisits (all := frames txs x qs rs) record'
      (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))) carry history
  rw [initEq,image] at made
  exact ⟨sep,req,data,src.post,src.paid,head,before,after,a,b,z,reqAddr.trans addr,made,
    source,exactSlots,good,zero,framesEq,ex,ex',past,history,ready,carry,future,all,zReady.same slot'⟩

end Provider

/-- Consume the suffix already produced by 'continuation'. Only the client's
    image is replaced. No provider constructor or pre-approved list of keys
    is required at the boundary. -/
def through (next : Bytes) (txs : List Transaction) (x : Address) (boot code : Bytes)
    (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit :=
  fun j item net _ qs k =>
    x ≠ item.target ∧ j.ledger.code x = code ∧ k.ledger.code x = code ∧
    ∀ op : Opening,
      let start := PairHistory.replaceImage item.target next k op
      let roots := net.map (snapshot start)
      start.ledger.code x = code ∧
      ∀ ys, ServiceRoots.admission roots start ys = true →
        ∀ rs final, driveJournal start ys = some (rs,final) →
          final.ledger.code x = code ∧
          (PairScope.check (fun key => LP.limit key.1 key.2) (Provider.keys txs x ds r w qs rs) = true →
            Provider.Chain txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded
              qs rs k start final)

theorem throughRule (accepted : Coverage.accepts next = true)
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (hit : ((init,rt)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init rt peers roles txs
      (through next txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
  intro d s fee found made j item net ready origin xs qs k fit ran
  obtain ⟨_,away,_,image⟩ := ready.role mem hit
  have placed : Bootstrap.Origin boot code x (Bootstrap.before x txs) (j.ledger.state.current x) := by
    obtain ⟨ne,_,hist⟩ := Bootstrap.created found active hit
    simpa only [j,Creation.activate,Opening.enter,ite_eq_right (Ne.symm ne)] using hist
  let role := roleItem ((init,rt)::peers) j (i,x)
  have member : role ∈ net := role_mem mem
  have free : guarded = false → Unlocked.check [role] j = true := by
    intro off
    simp [Unlocked.check,role,role_image hit,safeImage off,j,Creation.activate,Opening.enter]
  obtain ⟨images,prior⟩ := Provider.segment ready.installed ready.linked member
    (role_image hit) rfl free fit ran
  have kept := (congrFun images x).trans image
  refine ⟨away,image,kept,?_⟩
  intro op start roots
  have unchanged : start.ledger.code x = code := by
    simp [start,PairHistory.replaceImage,Opening.enter,away,kept]
  have all (addr) : Coverage.accepts (start.ledger.code addr) = true := by
    simp only [start,PairHistory.replaceImage,Opening.enter,images]
    split
    · exact accepted
    · exact ready.covered _
  obtain ⟨installed,linked⟩ := relink (net := net) (fun v m => (ready.linked v m).native) all
  refine ⟨unchanged,?_⟩
  intro ys admit rs final played
  have on : snapshot start role ∈ roots := List.mem_map_of_mem member
  have clear : guarded = false → Unlocked.check [snapshot start role] start = true := by
    intro off
    change (Unlocked.image (start.ledger.code x) && start.ledger.state.transient x 0 == 0) && true = true
    rw [unchanged,safeImage off]
    rfl
  obtain ⟨stable,later⟩ := Provider.segment installed linked on unchanged rfl clear
    ((ServiceRoots.decideAdmission installed linked ys).mp admit) played
  exact ⟨(congrFun stable _).trans unchanged,fun pass =>
    Provider.chain cert localProof placed prior rfl later (PairScope.separate pass)⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
