import FormalEVM.IR.Auto.Batch.PairMixedTotal
import FormalEVM.IR.Auto.Batch.PairScopedProvider
import FormalEVM.IR.Auto.Batch.PairTriple

/-! Link an arbitrary finite series of pool calls and direct local token calls.
A provider supplies both the settlement archive and the laws for its own
direct invocations. The client and individual providers may use different
state types, storage layouts and allowance domains. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory
set_option maxHeartbeats 1200000

structure MixedProvider where
  source : List Invocation → Source
  direct : World.Address → State → List Invocation → List Outcome → Prop

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}
    {guarded : Bool} {book : σ → Nat → Nat} {base : Nat} {qs : List PairScope.Request}

def directTokenHistory (code : Bytes) (ds : List (Endpoint σ)) (base : Nat)
    (book : σ → Nat → Nat) (safe : σ → Prop) (caller : World.Address) (j : State)
    (calls : List Invocation) (receipts : List Outcome) :=
  ∀ d ∈ ds, Every d (fun t f o => f.owner ≠ caller → j.ledger.code f.owner = code →
    DirectToken base book safe ds d t f o) j calls receipts

def mixedProvider (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (base : Nat) (book : σ → Nat → Nat) (safe : σ → Prop) : MixedProvider :=
  ⟨interleavedProvider boot code ds r w base, directTokenHistory code ds base book safe⟩

def MixedProof (src : MixedProvider) (P : Remote.EffectLaw)
    (claim : World.Address → State → List Invocation → List Outcome → List (List Calls.Visit) → Prop) : Prop :=
  ∀ ⦃τ : Type⦄ ⦃link : State → τ → Prop⦄
      ⦃step : State → τ → World.Frame → Outcome → τ → Prop⦄
      ⦃accept : τ → State → World.Frame → Outcome → List Calls.Visit → Prop⦄
      ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
      (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Interleave P caller link step accept calls j receipts final chunks →
    (src.source calls).setup caller j chunks → claim caller j calls receipts chunks

def MixedComplete (src : MixedProvider) (P : Remote.EffectLaw) :=
  MixedProof src P fun caller j calls receipts chunks =>
    Archive caller j.ledger.code (src.source calls).code (src.source calls).base j receipts chunks ∧
    src.direct caller j calls receipts

/-- The stock law is required only for the provider whose entire issue
is checked by the client. It uses the exact same setup as the ledger. -/
def MixedCheckedStock (src : MixedProvider) (P : Remote.EffectLaw) :=
  MixedProof src P fun _ j calls receipts chunks =>
    Stock j.ledger.code (src.source calls).code (src.source calls).base j receipts chunks

theorem mixedAudit
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base) :
    MixedComplete (mixedProvider boot code ds r w base book safe) P := by
  intro τ link step accept caller calls receipts final chunks runtime s peers op j path setup
  exact (path.audit empty cert noPeers policy acts std layout (fun _ _ => rfl) setup).2

theorem mixedCheckStock
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base)
    (total : SupplyReceipt book safe ds slots pairs events) :
    MixedCheckedStock (mixedProvider boot code ds r w base book safe) P := by
  intro τ link step accept caller calls receipts final chunks runtime s peers op j path setup
  exact (path.audit empty cert noPeers policy acts std layout (fun _ _ => rfl) setup).1 total

/-- The initial token history, children, and independent root calls all
use the same checked peer scope. Unrelated images need no coverage. -/
def mixedScopedProvider (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat)
    (base : Nat) (book : σ → Nat → Nat) (safe : σ → Prop)
    (qs : List PairScope.Request) : MixedProvider :=
  ⟨fun calls => ⟨code,base,fun caller j chunks =>
    ∀ x, involved caller calls chunks x → j.ledger.code x = code →
      PairScope.Selected ds r w qs chunks x ∧
      (∀ i ∈ calls, i.frame.owner ≠ caller → i.frame.owner = x → PairScope.Within ds r w qs i.frame) ∧
      Origin boot ds r w caller j x (PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe)))⟩,
    directTokenHistory code ds base book safe⟩

/-- Use one key domain for all root calls, child calls and origins. This
also works when the calls were gathered from distinct client versions. -/
theorem scopedInputs {caller : World.Address} {calls : List Invocation}
    {chunks : List (List Calls.Visit)} {j : State}
    (checked : PairScope.VisitScope ds r w qs)
    (setup : ((mixedScopedProvider boot code ds r w base book safe qs).source calls).setup caller j chunks) :
    let active := involved caller calls chunks
    let keys := PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe))
    let live : World.Address → LP.Scope := fun x =>
      if j.ledger.code x = code then keys else fun _ _ => True
    (∀ x, j.ledger.code x = code → LP.Separate (live x)) ∧
    (∀ x, active x → j.ledger.code x = code → Origin boot ds r w caller j x (live x)) ∧
    (∀ vs ∈ chunks, ∀ v ∈ vs, active v.frame.owner ∧ Covers ds r w (live v.frame.owner) v.frame) ∧
    (∀ i ∈ calls, i.frame.owner ≠ caller →
      active i.frame.owner ∧ Covers ds r w (live i.frame.owner) i.frame) := by
  let keys := PairScope.scope (PairScope.collect ds r w (qs.map PairScope.probe))
  let live : World.Address → LP.Scope := fun x =>
    if j.ledger.code x = code then keys else fun _ _ => True
  have inside : PairScope.Selected ds r w qs [] caller := by simp [PairScope.Selected]
  have facts := checked [] caller inside
  rw [selectedScope inside] at facts
  have sep : ∀ x, j.ledger.code x = code → LP.Separate (live x) := by
    intro x image
    simpa only [live,image,↓reduceIte] using facts.1
  have origin : ∀ x, involved caller calls chunks x → j.ledger.code x = code →
      Origin boot ds r w caller j x (live x) := by
    intro x seen image
    simpa only [live,image,↓reduceIte] using (setup x seen image).2.2
  have cover (f : World.Frame) (input : j.ledger.code f.owner = code → PairScope.Within ds r w qs f) :
      Covers ds r w (live f.owner) f := by
    unfold live
    split
    · rename_i image
      exact facts.2 f (input image)
    simp [Covers,PairReceipts.Readable,PairReceipts.Writable]
  exact ⟨sep,origin,
    (fun vs hv v mem =>
      let seen : involved caller calls chunks v.frame.owner := .inl ⟨vs,hv,v,mem,rfl⟩
      ⟨seen,cover _ (fun h => (setup _ seen h).1 vs hv v mem rfl)⟩),
    (fun i mem ne =>
      let seen : involved caller calls chunks i.frame.owner := .inr ⟨ne,i,mem,rfl⟩
      ⟨seen,cover _ (fun h => (setup _ seen h).2.1 i mem ne rfl)⟩)⟩

private theorem mixedScopedProof
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base) (checked : PairScope.VisitScope ds r w qs) :
    MixedProof (mixedScopedProvider boot code ds r w base book safe qs) P
      (fun caller j calls receipts chunks =>
        (SupplyReceipt book safe ds slots pairs events → Stock j.ledger.code code base j receipts chunks) ∧
        Archive caller j.ledger.code code base j receipts chunks ∧
        directTokenHistory code ds base book safe caller j calls receipts) := by
  intro τ link step accept caller calls receipts final chunks runtime s peers op j path setup
  obtain ⟨sep,origin,pool,direct⟩ := scopedInputs checked setup
  obtain ⟨_,start,_⟩ := initialBooks empty cert noPeers policy (fun _ _ => rfl) sep origin
  obtain ⟨_,_,result⟩ := path.account cert policy acts std layout sep rfl start pool direct
  exact result

theorem mixedScopedAudit
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base) (checked : PairScope.VisitScope ds r w qs) :
    MixedComplete (mixedScopedProvider boot code ds r w base book safe qs) P := by
  intro τ link step accept caller calls receipts final chunks runtime s peers op j path setup
  exact (mixedScopedProof empty cert noPeers policy acts std layout checked runtime s peers op path setup).2

theorem mixedScopedCheckStock
    (empty : σ) (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (noPeers : IR.Auto.Coverage.NoPeers ds gs)
    (policy : guarded = false → localRows gs = true)
    (acts : LocalAt code (RespondsAt guarded code slots pairs safe p events ds gs r w) P)
    (std : Standard book ds) (layout : Physical book slots base) (checked : PairScope.VisitScope ds r w qs)
    (total : SupplyReceipt book safe ds slots pairs events) :
    MixedCheckedStock (mixedScopedProvider boot code ds r w base book safe qs) P := by
  intro τ link step accept caller calls receipts final chunks runtime s peers op j path setup
  exact (mixedScopedProof empty cert noPeers policy acts std layout checked runtime s peers op path setup).1 total

variable {roles : List (List Header)} {targets : σ → List Nat} {codes : List Bytes}
    {domain : Domain} {xy xz yz : Bool} {d : Endpoint σ} {header : Header}
    {x y lp : σ → Nat} {flow : Rule σ} {L R T : MixedProvider}

/-- The client's scope is applied only to client calls, even if an unrelated
token exposes the same ABI. All other roots must be local and run their own
code. Every invocation has a receipt, including reverted requests. -/
def MixedSeries (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (ds : List (Endpoint σ)) (r w : List Nat)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) (domain : Domain)
    (result : World.Address → State → List Invocation → List Outcome → List (List Calls.Visit) → σ → Prop) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, i.frame.codeAt = i.frame.owner) →
    domain.Allows ds r w (calls.filter fun i => i.frame.owner == request.addr) →
    (∀ i ∈ calls, i.frame.owner ≠ request.addr →
      World.Calls.precompile i.frame.codeAt = false ∧
        World.Execution.Coverage.localOnly (peers.code i.frame.codeAt) = true) →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) codes = true) →
    let start := Creation.activate request.addr runtime s peers op
    ∃ a b receipts final chunks, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      DSL.Fixed.History ds a b ∧ Fits slots b (project final request.addr) ∧
      (∃ (linked : State → σ → Prop), ∃ step tables,
        (∀ t z, linked t z → targets z = targets a ∧ Fits slots z (project t request.addr)) ∧
        Interleave P request.addr linked step (PairHistory.Accepted ds slots tables)
          calls start receipts final chunks) ∧
      result request.addr start calls receipts chunks a

private theorem mixedSeries
    {result : World.Address → State → List Invocation → List Outcome → List (List Calls.Visit) → σ → Prop}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (services : Remote.Services P roles codes) (scope : domain.Valid ds r w)
    (applyRule : ∀ ⦃request : Creation.Request⦄ ⦃data : Bytes⦄ ⦃a calls receipts final chunks⦄
        (s : Storage.State) (peers : World.Calls.Ledger Accounts) (op : Opening) (live : LP.Scope),
      let j := Creation.activate request.addr code s peers op
      invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins j.ledger.code (targets a) codes = true →
      Interleave P request.addr (fun t z =>
          Linked request.addr j.ledger.code code (Ready live slots pairs safe) t z ∧ targets z = targets a)
        (Receipt p events slots pairs ds (groups gs r w)) (PairHistory.Accepted ds slots pairs)
        calls j receipts final chunks → result request.addr j calls receipts chunks a) :
    MixedSeries boot code plan ctor slots ds r w targets codes P domain result := by
  intro req data runtime s fee peers op calls made native direct inputs leaves installed start
  obtain ⟨live,sep,cover⟩ := scope.cover inputs
  obtain ⟨_,_,eq,a,initial,exactSlots,valid,good,zero⟩ := cert.installed.deployed made
  subst runtime
  obtain ⟨image,current⟩ := Creation.activated (addr := req.addr) (code := code)
    (s := s) (peers := peers) (opening := op)
  have ready : Ready live slots pairs safe a s :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  have linked : Linked req.addr start.ledger.code code (Ready live slots pairs safe) start a :=
    ⟨⟨image,ready.same current⟩,rfl,rfl⟩
  have localOnly : ∀ i ∈ calls, i.frame.owner ≠ req.addr →
      World.Calls.precompile i.frame.codeAt = false ∧
        World.Execution.Coverage.localOnly (start.ledger.code i.frame.codeAt) = true := by
    intro i mem other
    have away : i.frame.codeAt ≠ req.addr := by rw [direct i mem]; exact other
    change _ ∧ World.Execution.Coverage.localOnly
      (if i.frame.codeAt = req.addr then code else peers.code i.frame.codeAt) = true
    rw [ite_eq_right away]
    exact leaves i mem other
  have pins := installed a initial
  have covered := fun i mem owner => cover i (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr owner⟩)
  obtain ⟨receipts,final,ran⟩ := interleaveTotal cert fixed routes supplied pins native sep direct
    covered localOnly linked
  obtain ⟨b,chunks,post,history,path⟩ := interleave cert fixed routes services pins native sep direct
    covered localOnly linked .nil ran
  refine ⟨a,b,receipts,final,chunks,initial,ran,history,post.1.2.1.1,⟨_,_,_,?_,path⟩,
    applyRule (data := data) s peers op live initial pins path⟩
  exact fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩

def MixedHistory (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (ds : List (Endpoint σ)) (r w : List Nat)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) (L R : MixedProvider)
    (d : Endpoint σ) (x y : σ → Nat) (flow : Rule σ) (result : ResultRule σ)
    (domain : Domain) (xy : Bool) :=
  MixedSeries boot code plan ctor slots ds r w targets codes P domain fun caller j calls receipts chunks a =>
    ∃ X Y : World.Address, x a = X.val ∧ y a = Y.val ∧
      ((xy = false → X ≠ Y) → (L.source calls).setup caller j chunks →
        (R.source calls).setup caller j chunks →
        L.direct caller j calls receipts ∧ R.direct caller j calls receipts ∧
        Every d (fun t f o => f.owner = caller →
          Settlement slots (L.source calls) (R.source calls) X Y x y flow result t f o) j calls receipts)

theorem mixedHistory {result : ResultRule σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (services : Remote.Services P roles codes)
    (left : MixedComplete L P) (right : MixedComplete R P)
    (selected : ∀ calls, Selected targets codes (L.source calls) (R.source calls) x y)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : Consequence x y flow result)
    (scope : domain.Valid ds r w) (apartXY : Distinct ctor x y xy) :
    MixedHistory boot code plan ctor slots ds r w targets codes P L R d x y flow result domain xy := by
  apply mixedSeries cert fixed routes supplied services scope
  intro req data a calls receipts final chunks s peers op live j initial pins path
  obtain ⟨_,_,lx,ry⟩ := selected calls a a rfl
  obtain ⟨X,hx⟩ := address pins lx
  obtain ⟨Y,hy⟩ := address pins ry
  refine ⟨X,Y,hx,hy,?_⟩
  intro hxy setupX setupY
  have apart := apartXY.resolve initial hx hy hxy
  obtain ⟨ax,dx⟩ := left code s peers op path setupX
  obtain ⟨ay,dy⟩ := right code s peers op path setupY
  have books : Books [L.source calls,R.source calls] req.addr j.ledger.code j receipts chunks :=
    .cons ax (.cons ay .nil)
  refine ⟨dx,dy,path.every proof (fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩) books pins ?_⟩
  intro t z f tr j o same fit post rule paid
  obtain ⟨xs,ys,addrX,addrY⟩ := selected calls a t same
  rw [hx] at addrX
  rw [hy] at addrY
  exact ⟨t,z,tr,xs.trans hx,ys.trans hy,fit,post,rule,derive rule (xs.trans hx) (ys.trans hy) apart
    (paid _ List.mem_cons_self X addrX) (paid _ (.tail _ List.mem_cons_self) Y addrY)⟩

def MixedTripleHistory (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (ds : List (Endpoint σ)) (r w : List Nat)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) (L R T : MixedProvider)
    (d : Endpoint σ) (x y lp : σ → Nat) (flow : Rule σ) (result : TripleRule σ)
    (domain : Domain) (xy xz yz : Bool) :=
  MixedSeries boot code plan ctor slots ds r w targets codes P domain fun caller j calls receipts chunks a =>
    ∃ X Y Z : World.Address, x a = X.val ∧ y a = Y.val ∧ lp a = Z.val ∧
      ((xy = false → X ≠ Y) → (xz = false → X ≠ Z) → (yz = false → Y ≠ Z) →
        (L.source calls).setup caller j chunks → (R.source calls).setup caller j chunks →
        (T.source calls).setup caller j chunks →
        L.direct caller j calls receipts ∧ R.direct caller j calls receipts ∧
        T.direct caller j calls receipts ∧
        Every d (fun t f o => f.owner = caller →
          TripleSettlement slots (L.source calls) (R.source calls) (T.source calls)
            X Y Z x y lp flow result t f o) j calls receipts)

theorem mixedTripleHistory {result : TripleRule σ}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (fixed : FixedPeers targets ds) (routes : Routes roles targets ds)
    (supplied : Remote.Supplies roles codes) (services : Remote.Services P roles codes)
    (left : MixedComplete L P) (right : MixedComplete R P) (third : MixedComplete T P)
    (selected : ∀ calls, TripleSelected targets codes (L.source calls) (R.source calls) (T.source calls) x y lp)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : TripleConsequence x y lp flow result)
    (scope : domain.Valid ds r w) (apartXY : Distinct ctor x y xy)
    (apartXZ : Distinct ctor x lp xz) (apartYZ : Distinct ctor y lp yz) :
    MixedTripleHistory boot code plan ctor slots ds r w targets codes P L R T d x y lp flow result domain xy xz yz := by
  apply mixedSeries cert fixed routes supplied services scope
  intro req data a calls receipts final chunks s peers op live j initial pins path
  obtain ⟨_,_,_,lx,ry,tz⟩ := selected calls a a rfl
  obtain ⟨X,hx⟩ := address pins lx
  obtain ⟨Y,hy⟩ := address pins ry
  obtain ⟨Z,hz⟩ := address pins tz
  refine ⟨X,Y,Z,hx,hy,hz,?_⟩
  intro hxy hxz hyz setupX setupY setupZ
  have xy := apartXY.resolve initial hx hy hxy
  have xz := apartXZ.resolve initial hx hz hxz
  have yz := apartYZ.resolve initial hy hz hyz
  obtain ⟨ax,dx⟩ := left code s peers op path setupX
  obtain ⟨ay,dy⟩ := right code s peers op path setupY
  obtain ⟨az,dz⟩ := third code s peers op path setupZ
  have books : Books [L.source calls,R.source calls,T.source calls] req.addr j.ledger.code j receipts chunks :=
    .cons ax (.cons ay (.cons az .nil))
  refine ⟨dx,dy,dz,path.every proof (fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩) books pins ?_⟩
  intro t z f tr j o same fit post rule paid
  obtain ⟨xs,ys,zs,addrX,addrY,addrZ⟩ := selected calls a t same
  rw [hx] at addrX
  rw [hy] at addrY
  rw [hz] at addrZ
  exact ⟨t,z,tr,xs.trans hx,ys.trans hy,zs.trans hz,fit,post,rule,
    derive rule (xs.trans hx) (ys.trans hy) (zs.trans hz) xy xz yz
      (paid _ List.mem_cons_self X addrX) (paid _ (.tail _ List.mem_cons_self) Y addrY)
      (paid _ (.tail _ (.tail _ List.mem_cons_self)) Z addrZ)⟩

end FormalEVM.IR.Auto.Batch.Asset
