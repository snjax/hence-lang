import FormalEVM.IR.Auto.Batch.PairDomain
import FormalEVM.IR.Auto.Batch.PairExchange
import FormalEVM.IR.Auto.Batch.PairReserve

/-! Composition rule for two independently verified token histories. All
three proofs refer to the same physical world and the same sequence of visits. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

structure Source where
  code : Bytes
  base : Nat
  setup : World.Address → State → List (List Calls.Visit) → Prop

def provider (boot code : Bytes) (ds : List (Endpoint σ)) (r w : List Nat) (base : Nat) : Source :=
  ⟨code, base, Provenance boot code ds r w⟩

abbrev ResultRule (σ : Type) := σ → World.Frame → Transcript → σ → World.Address → World.Address →
  Nat → Nat → State → State → Prop

abbrev Rule (σ : Type) := σ → World.Frame → Transcript → σ → Prop

def Consequence (x y : σ → Nat) (flow : Rule σ) (result : ResultRule σ) :=
  ∀ ⦃s f tr b X Y bx byY opening closing⦄, flow s f tr b →
    x s = X.val → y s = Y.val → X ≠ Y →
    (Used X tr → Recorded bx opening closing f.owner X tr) →
    (Used Y tr → Recorded byY opening closing f.owner Y tr) →
    result s f tr b X Y bx byY opening closing

abbrev Exchange (fee scale : Nat) : ResultRule σ :=
  fun _ f _ _ => ExchangeResult fee scale f

theorem exchange {x y : σ → Nat} {fee scale : Nat} :
    Consequence x y (ExchangeFlow x y fee scale) (Exchange fee scale) := by
  intro s f tr b X Y bx byY opening closing flow hx hy apart left right
  apply exchangeResult flow hx hy apart
  · obtain ⟨_,_,_,_,shape,_⟩ := flow
    rw [shape] at left ⊢
    exact left ⟨_,List.mem_cons_self,hx⟩
  · obtain ⟨_,_,_,_,shape,_⟩ := flow
    rw [shape] at right ⊢
    exact right ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hy⟩

/-- When the pool itself supplies liquidity both endpoints alias. The
source rule and the complete token ledger still apply to such frames. -/
def FromUser (rule : ResultRule σ) : ResultRule σ :=
  fun s f tr b X Y bx byY j k => f.sender ≠ f.owner → rule s f tr b X Y bx byY j k

theorem seed {x y supply : σ → Nat} {book : σ → Nat → Nat} :
    Consequence x y (SeedFlow x y book supply) (FromUser (SeedResult x y book supply)) := by
  intro s f tr b X Y bx byY opening closing flow hx hy apart left right user
  obtain ⟨l,r⟩ := seedUsed flow hx hy
  exact seedResult flow hx hy apart user (left l) (right r)

theorem shares {x y supply : σ → Nat} {book : σ → Nat → Nat} {side : LiquiditySide} :
    Consequence x y (SharesFlow side x y book supply)
      (FromUser (SharesResult side x y book supply)) := by
  intro s f tr b X Y bx byY opening closing flow hx hy apart left right user
  obtain ⟨l,r⟩ := sharesUsed flow hx hy
  exact sharesResult flow hx hy apart user (left l) (right r)

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}
    {d : Endpoint σ} {header : Header} {x y : σ → Nat} {flow : Rule σ}
    {result : ResultRule σ} {targets : σ → List Nat} {codes : List Bytes}
    {L R : Source} {caller X Y : World.Address}

def Selected (targets : σ → List Nat) (codes : List Bytes) (L R : Source) (x y : σ → Nat) :=
  ∀ a s, targets s = targets a →
    x s = x a ∧ y s = y a ∧ (x a,L.code) ∈ (targets a).zip codes ∧ (y a,R.code) ∈ (targets a).zip codes

def Settlement (slots : σ → List Nat) (L R : Source) (X Y : World.Address)
    (x y : σ → Nat) (flow : Rule σ) (result : ResultRule σ)
    (opening : State) (f : World.Frame) (o : Outcome) :=
  ∃ a b tr, x a = X.val ∧ y a = Y.val ∧ Fits slots a (project opening f.owner) ∧
    Fits slots b (project o.pending f.owner) ∧ flow a f tr b ∧
    result a f tr b X Y L.base R.base opening o.pending

/-- The same receipt may require any number of token ledgers. Providers
can share code as long as the corresponding targets are pinned. -/
def Books (sources : List Source) (caller : World.Address) (images : Remote.Images)
    (j : State) (receipts : List Outcome) (chunks : List (List Calls.Visit)) :=
  ∀ src ∈ sources, Archive caller images src.code src.base j receipts chunks

def Payments (sources : List Source) (ns : List Nat) (codes : List Bytes)
    (opening closing : State) (f : World.Frame) (tr : Transcript) :=
  ∀ src ∈ sources, ∀ t : World.Address, (t.val,src.code) ∈ ns.zip codes →
    Used t tr → Recorded src.base opening closing f.owner t tr

theorem every {images : Remote.Images} {a s b : σ} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Calls.Visit)} {j final : State}
    {linked : State → σ → Prop} {step : State → σ → World.Frame → Outcome → σ → Prop}
    {sources : List Source} {claim : State → World.Frame → Outcome → Prop}
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (steps : Dialogues linked step (PairHistory.Accepted ds slots pairs)
      calls j s receipts final b chunks)
    (connected : ∀ ⦃t z⦄, linked t z → targets z = targets a ∧ Fits slots z (project t caller))
    (books : Books sources caller images j receipts chunks)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (pins : Remote.pins images (targets a) codes = true)
    (derive : ∀ ⦃s z f tr j o⦄, targets s = targets a → Fits slots s (project j f.owner) →
      Fits slots z (project o.pending f.owner) → flow s f tr z →
      Payments sources (targets a) codes j o.pending f tr → claim j f o) :
    Every d claim j calls receipts := by
  induction steps with
  | nil => exact .nil
  | @cons i rest j s o next receipts final last vs chunks pre entry step observed _ ih =>
    refine .cons ?_ (ih ?_ (fun i mem => direct i (.tail _ mem)))
    · intro hit ok
      obtain ⟨z,post,rule⟩ := proof.2.2.2 _ _ _ _ _ observed hit ok
      obtain ⟨same,fit⟩ := connected pre
      have owner := (direct i List.mem_cons_self).2
      rw [← owner] at fit
      refine derive same fit ?_ rule ?_
      · rcases post with h | h
        · exact h.fits
        · exact Applied.fits (s := {current := _}) h.2
      · intro src mem t pinned
        rw [owner]
        cases books src mem with
        | cons paid _ _ => exact paid ok t (pinnedAt pins pinned)
    · intro src mem
      cases books src mem with
      | cons _ _ tail => exact tail

theorem address {images : Remote.Images} {n : Nat} {c : Bytes} {ns : List Nat}
    (pins : Remote.pins images ns codes = true) (mem : (n,c) ∈ ns.zip codes) :
    ∃ x : World.Address, n = x.val := by
  induction ns generalizing codes with
  | nil => simp at mem
  | cons a ns ih =>
    cases codes with
    | nil => simp at mem
    | cons b cs =>
      obtain ⟨here,tail⟩ := (Bool.and_eq_true _ _).mp pins
      rcases List.mem_cons.mp mem with same | later
      · by_cases h : a < 2^160
        · exact ⟨⟨a,h⟩,(Prod.mk.inj same).1⟩
        simp [Remote.registered,h] at here
      exact ih tail later

def History (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (ds : List (Endpoint σ)) (r w : List Nat)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) (L R : Source)
    (d : Endpoint σ) (x y : σ → Nat) (flow : Rule σ) (result : ResultRule σ)
    (domain : Domain) (xy : Bool) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    domain.Allows ds r w calls →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) codes = true) →
    let start := Creation.activate request.addr runtime s peers op
    ∃ a receipts final chunks X Y, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      Timeline P request.addr calls start receipts final chunks ∧
      x a = X.val ∧ y a = Y.val ∧
      ((xy = false → X ≠ Y) → L.setup request.addr start chunks → R.setup request.addr start chunks →
        Every d (Settlement slots L R X Y x y flow result) start calls receipts)

def Complete (src : Source) (P : Remote.EffectLaw) :=
  ∀ ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
      (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Timeline P caller calls j receipts final chunks → src.setup caller j chunks →
      Archive caller j.ledger.code src.code src.base j receipts chunks

theorem history
    {domain : Domain} {xy : Bool}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (world : WithServices boot code plan ctor slots pairs safe p events ds gs r w targets codes P)
    (left : Complete L P) (right : Complete R P)
    (selected : Selected targets codes L R x y)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : Consequence x y flow result)
    (scope : domain.Valid ds r w) (apartXY : Distinct ctor x y xy) :
    History boot code plan ctor slots ds r w targets codes P L R d x y flow result domain xy := by
  intro req data runtime s fee peers op calls made native direct inputs installed
  obtain ⟨live,sep,cover⟩ := scope.cover inputs
  obtain ⟨_,_,rfl,_⟩ := cert.installed.deployed made
  obtain ⟨a,b,receipts,final,chunks,initial,ran,path,steps⟩ :=
    world peers op calls live made native direct sep cover installed
  have pins := installed a initial
  obtain ⟨_,_,lx,ry⟩ := selected a a rfl
  obtain ⟨X,hx⟩ := address pins lx
  obtain ⟨Y,hy⟩ := address pins ry
  refine ⟨a,receipts,final,chunks,X,Y,initial,ran,path,hx,hy,?_⟩
  intro hxy setupX setupY
  have apart := apartXY.resolve initial hx hy hxy
  have books : Books [L,R] req.addr (Creation.activate req.addr runtime s peers op).ledger.code
      (Creation.activate req.addr runtime s peers op) receipts chunks := by
    intro src mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact left runtime s peers op path setupX
    · exact right runtime s peers op path setupY
  apply every proof steps (fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩) books direct pins
  intro t z f tr j o same fit post rule paid
  obtain ⟨xs,ys,addrX,addrY⟩ := selected a t same
  rw [hx] at addrX
  rw [hy] at addrY
  exact ⟨t,z,tr,xs.trans hx,ys.trans hy,fit,post,rule,derive rule (xs.trans hx) (ys.trans hy) apart
    (paid L (by simp) X addrX) (paid R (by simp) Y addrY)⟩

end FormalEVM.IR.Auto.Batch.Asset
