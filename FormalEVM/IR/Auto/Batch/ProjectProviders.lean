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

private structure Segment (guarded : Bool) (x : Address) (code : Bytes) (j : State)
    (qs : List RecordedCall) (k : State) : Prop where
  image : j.ledger.code x = code
  play : ∃ xs, driveJournal j xs = some (qs,k)
  direct : ∀ q ∈ qs, q.frame.owner = x →
    q.frame.codeAt = q.frame.owner ∧ PairNetwork.gate guarded q.entry q.frame
  nested : ∀ q ∈ qs, q.frame.owner ≠ x → ∀ ⦃u f⦄, f.owner = x →
    Coverage.Descendant q.entry q.frame u f → PairNetwork.gate guarded u f
  projected : ∃ calls last, Projection.Extracts x qs calls ∧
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
  have admitted := ok (fun _ _ => trivial)
  obtain ⟨calls,last,ex,record,_,same⟩ := admitted.2.2 item (.head _)
  rw [image,post] at record
  refine ⟨images,(installed item member).trans image,⟨xs,ran⟩,?_,?_,calls,last,ex,record,same⟩
  · intro q m own
    have valid := admitted.1.direct item (.head _) q m own
    exact ⟨valid.1,valid.2.1⟩
  · intro q m away u f own node
    exact (admitted.1.nested item (.head _) q m away own node).1

private theorem Segment.link {j k : State} {qs} {all : List Frame} {a : σ}
    (seg : Segment guarded x code j qs k)
    (inside : Checks.footprint x qs ⊆ all)
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (sep : LP.Separate (PairScope.scope (PairNetwork.keys ds r w all)))
    (initial : PairHistory.Ready (PairScope.scope (PairNetwork.keys ds r w all))
       slots pairs safe a (project j x)) :
    ServiceReplay.Linked (PairNetwork.leaf x cert policy quiet sep) a qs k := by
  obtain ⟨xs,ran⟩ := seg.play
  let l := PairNetwork.leaf x cert policy quiet sep
  refine ServiceReplay.linkAt l ⟨seg.image,initial⟩ ran ?_ ?_
    (fun q m own => (seg.direct q m own).2) seg.nested
  · intro q m own
    exact ⟨(seg.direct q m own).1.trans own,PairNetwork.includes (inside
      (List.mem_flatMap.mpr ⟨q,m,List.mem_filter.mpr ⟨.head _,beq_iff_eq.mpr own⟩⟩))⟩
  · intro q m o h own
    exact PairNetwork.includes (inside (List.mem_flatMap.mpr ⟨q,m,List.mem_filter.mpr
        ⟨.tail _ (List.mem_map.mpr ⟨o,h,rfl⟩),beq_iff_eq.mpr own⟩⟩))

/-- A leaf postcondition that preserves P also preserves it under arbitrary
    nesting and discards. In particular P can be DSL reachability from the
    provider constructor. No transition is assumed for unvisited frames. -/
theorem preserves {l : LeafSpec σ} {P : σ → Prop}
    (change : ∀ ⦃j f o a b⦄, l.post j f o a b → P a → P b)
    {a b : σ} {qs} (seq : Sequence l a qs b) (initial : P a) : P b := by
  have nested {j proc out s t u} (flow : l.Flow j proc out s t u) (saved : P s) (now : P t) :
      P u := by
    induction flow with
    | next _ _ ih => exact ih saved now
    | halt => split <;> assumption
    | @enter _ _ ticket _ _ _ _ _ _ _ _ direct _ _ child rest =>
      apply rest saved
      split
      · by_cases own : ticket.child.owner = l.target
        · exact change (direct own).2.2.1 now
        · exact child own now now
      · exact now
  induction seq with
  | nil => exact initial
  | @cons q _ _ _ _ _ here other _ _ ih =>
    apply ih
    split
    · by_cases own : q.frame.owner = l.target
      · exact change (here own).2.1 initial
      · exact nested (other own) initial initial
    · exact initial

private theorem appendPath {ready : σ → EVM.Storage.State → Prop} {receipt : RecordedCall → σ → σ → Prop}
    {a b c : σ} {qs rs} (left : PairNetwork.Path ready receipt a qs b)
    (right : PairNetwork.Path ready receipt b rs c) : PairNetwork.Path ready receipt a (qs ++ rs) c := by
  induction left with
  | nil => exact right
  | cons pre h post _ ih => exact .cons pre h post (ih right)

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
    The two projections retain the discard bits and the actual messages.
    The nested execution additionally includes tentative visits under
    reverted parents. One checkpoint threads both execution trees across
    the image switch with exactly the same scope and creation prefix. -/
def Chain (txs : List Transaction) (x : Address) (boot code : Bytes) (p0 : Timed.Plan)
    (ctor : Constructor σ) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (safe : σ → Prop) (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ))
    (gs : List (IR.Auto.Coverage.Group σ)) (r w : List Nat) (guarded : Bool)
    (qs rs : List RecordedCall) (j k start final : State) :=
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
    PairHistory.Ready live slots pairs safe z (project final x) ∧
    ∃ (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
      (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
      (quiet : World.Execution.Coverage.localOnly code = true) (sep : LP.Separate live),
      let l := PairNetwork.leaf x cert policy quiet sep
      ∃ opening checkpoint ending, follows a head opening ∧ History ds a opening ∧
        l.ready j opening ∧ ServiceReplay.Linked l opening qs k ∧
        Sequence l opening qs checkpoint ∧ l.ready k checkpoint ∧
        History ds a checkpoint ∧ l.ready start checkpoint ∧ ServiceReplay.Linked l checkpoint rs final ∧
        Sequence l checkpoint rs ending ∧ l.ready final ending ∧ History ds a ending

private theorem chain {j k start final : State} {qs rs : List RecordedCall}
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (origin : Bootstrap.Origin boot code x (Bootstrap.before x txs) (j.ledger.state.current x))
    (prior : Segment guarded x code j qs k)
    (same : start.ledger.state.current x = k.ledger.state.current x)
    (later : Segment guarded x code start rs final)
    (sep : LP.Separate (PairScope.scope (keys txs x ds r w qs rs))) :
    Chain txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded qs rs j k start final := by
  let fs := Bootstrap.before x txs
  let live := PairScope.scope (keys txs x ds r w qs rs)
  let d := peer j ⟨x,code,none⟩
  have first : Checks.footprint x qs ⊆ frames txs x qs rs :=
    fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have second : Checks.footprint x rs ⊆ frames txs x qs rs :=
    fun _ h => List.mem_append_right _ (List.mem_append_right _ h)
  obtain ⟨before,mid,ex,record,slot⟩ := prior.projected
  obtain ⟨after,last,ex',record',slot'⟩ := later.projected
  have rule := Bootstrap.liftRule (item := d) origin rfl (fun _ h => PairNetwork.rule cert policy h)
  obtain ⟨src,head,stored,addr,image,framesEq,endEq,req,data,a,opening,reqAddr,initEq,made,
      source,exactSlots,good,zero,prefixPath,initial,initHistory,_⟩ :=
    rule live ⟨sep,Bootstrap.covered fs _⟩ [] (project j x) .nil
  rw [List.append_nil] at prefixPath
  have entry : PairHistory.Ready live slots pairs safe opening (project j x) := initial.same endEq
  obtain ⟨b,past,bReady,history⟩ := PairNetwork.audit cert policy sep
    (includeVisits record first) entry initHistory
  have ready : PairHistory.Ready live slots pairs safe b (project k x) := bReady.same slot
  have carry : PairHistory.Ready live slots pairs safe b (project start x) := ready.same same
  obtain ⟨z,future,zReady,all⟩ := PairNetwork.audit cert policy sep
    (includeVisits record' second) carry history
  rw [initEq,image] at made
  have seen := prior.link first cert policy quiet sep entry
  obtain ⟨checkpoint,seq,prev⟩ := seen.2
  have resumed := prev.2.same (t := project start x) same
  have again := later.link second cert policy quiet sep resumed
  obtain ⟨ending,suffixSeq,atEnd⟩ := again.2
  have advance : ∀ ⦃u f o m n⦄, (PairNetwork.leaf x cert policy quiet sep).post u f o m n →
      History ds a m → History ds a n := fun _ _ _ _ _ receipt => receipt.transition.advance
  have reachable := preserves advance seq initHistory
  exact ⟨sep,req,data,src.post,src.paid,head,before,after,a,b,z,reqAddr.trans addr,made,
    source,exactSlots,good,zero,framesEq,ex,ex',appendPath prefixPath past,history,ready,carry,
    future,all,zReady.same slot',cert,policy,quiet,sep,opening,checkpoint,ending,prefixPath,initHistory,
    ⟨prior.image,entry⟩,seen,seq,prev,reachable,⟨later.image,resumed⟩,again,suffixSeq,atEnd,
    preserves advance suffixSeq reachable⟩

end Provider

/-- A journal can resume after any change preserving this provider's storage,
    code and free entry lock. The caller must justify those facts for its
    particular boundary. Key separation covers both journals together. -/
def across (txs : List Transaction) (x : Address) (boot code : Bytes)
    (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit :=
  fun j item net _ qs k =>
    x ≠ item.target ∧ j.ledger.code x = code ∧ k.ledger.code x = code ∧
    k.ledger.code = j.ledger.code ∧
    ∀ start : State, start.ledger.state.current x = k.ledger.state.current x →
      start.ledger.code x = code → start.ledger.state.transient x 0 = 0 →
      (∀ a, Coverage.accepts (start.ledger.code a) = true) →
      let roots := net.map (snapshot start)
      start.ledger.code x = code ∧
      ∀ ys, ServiceRoots.admission roots start ys = true →
        ∀ rs final, driveJournal start ys = some (rs,final) →
          final.ledger.code x = code ∧
          (PairScope.check (fun key => LP.limit key.1 key.2) (Provider.keys txs x ds r w qs rs) = true →
            Provider.Chain txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded
              qs rs j k start final)

theorem acrossRule
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,rt)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init rt peers roles txs
      (across txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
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
  refine ⟨away,image,kept,images,?_⟩
  intro start same unchanged fresh all roots
  obtain ⟨installed,linked⟩ := relink (net := net) (fun v m => (ready.linked v m).native) all
  refine ⟨unchanged,?_⟩
  intro ys admit rs final played
  have on : snapshot start role ∈ roots := List.mem_map_of_mem member
  have clear : guarded = false → Unlocked.check [snapshot start role] start = true := by
    intro off
    change (Unlocked.image (start.ledger.code x) && start.ledger.state.transient x 0 == 0) && true = true
    rw [unchanged,safeImage off,fresh]
    rfl
  obtain ⟨stable,later⟩ := Provider.segment installed linked on unchanged rfl clear
    ((ServiceRoots.decideAdmission installed linked ys).mp admit) played
  exact ⟨(congrFun stable _).trans unchanged,fun pass =>
    Provider.chain cert localProof quiet placed prior same later (PairScope.separate pass)⟩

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
              qs rs j k start final)

theorem throughRule (accepted : Coverage.accepts next = true)
    (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,rt)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init rt peers roles txs
      (through next txs x boot code p0 ctor slots pairs safe p events ds gs r w guarded) := by
  intro d s fee found made j item net ready origin xs qs k fit ran
  obtain ⟨away,image,kept,images,resume⟩ := acrossRule cert localProof safeImage quiet hit mem active
    found made ready origin fit ran
  refine ⟨away,image,kept,?_⟩
  intro op start
  refine resume start rfl ?_ rfl ?_
  · change x ≠ item.target at away
    simp [start,PairHistory.replaceImage,Opening.enter,away,kept]
  · intro addr
    simp only [start,PairHistory.replaceImage,Opening.enter,images]
    split
    · exact accepted
    · exact ready.covered _

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
