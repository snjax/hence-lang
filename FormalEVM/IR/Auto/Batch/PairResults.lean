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

private theorem every {images : Remote.Images} {a s b : σ} {calls : List Invocation}
    {receipts : List Outcome} {chunks : List (List Calls.Visit)} {j final : State}
    {linked : State → σ → Prop} {step : State → σ → World.Frame → Outcome → σ → Prop}
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : Consequence x y flow result)
    (selected : Selected targets codes L R x y)
    (steps : Dialogues linked step (PairHistory.Accepted ds slots pairs)
      calls j s receipts final b chunks)
    (connected : ∀ ⦃t z⦄, linked t z → targets z = targets a ∧ Fits slots z (project t caller))
    (left : Archive caller images L.code L.base j receipts chunks)
    (right : Archive caller images R.code R.base j receipts chunks)
    (direct : ∀ i ∈ calls, Direct caller i.frame)
    (pins : Remote.pins images (targets a) codes = true)
    (hx : x a = X.val) (hy : y a = Y.val) (apart : X ≠ Y) :
    Every d (Settlement slots L R X Y x y flow result) j calls receipts := by
  induction steps with
  | nil => exact .nil
  | @cons i rest j s o next receipts final last vs chunks pre entry step observed _ ih =>
    cases left with
    | cons paidX _ moreX =>
    cases right with
    | cons paidY _ moreY =>
    refine .cons ?_ (ih moreX moreY (fun i mem => direct i (.tail _ mem)))
    intro hit ok
    obtain ⟨z,post,rule⟩ := proof.2.2.2 _ _ _ _ _ observed hit ok
    obtain ⟨same,fit⟩ := connected pre
    obtain ⟨xs,ys,addrX,addrY⟩ := selected a s same
    rw [hx] at addrX
    rw [hy] at addrY
    have owner := (direct i List.mem_cons_self).2
    rw [← owner] at fit
    refine ⟨s,z,_,xs.trans hx,ys.trans hy,fit,?_,rule,derive rule (xs.trans hx) (ys.trans hy) apart ?_ ?_⟩
    · rcases post with h | h
      · exact h.fits
      · exact Applied.fits (s := {current := _}) h.2
    · rw [owner]
      exact paidX ok X (pinnedAt pins addrX)
    · rw [owner]
      exact paidY ok Y (pinnedAt pins addrY)

private theorem address {images : Remote.Images} {n : Nat} {c : Bytes} {ns : List Nat}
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
    (d : Endpoint σ) (x y : σ → Nat) (flow : Rule σ) (result : ResultRule σ) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation) (live : LP.Scope),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    LP.Separate live → (∀ i ∈ calls, Covers ds r w live i.frame) →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) codes = true) →
    let start := Creation.activate request.addr runtime s peers op
    ∃ a receipts final chunks X Y, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      Timeline P request.addr calls start receipts final chunks ∧
      x a = X.val ∧ y a = Y.val ∧
      (X ≠ Y → L.setup request.addr start chunks → R.setup request.addr start chunks →
        Every d (Settlement slots L R X Y x y flow result) start calls receipts)

def Complete (src : Source) (P : Remote.EffectLaw) :=
  ∀ ⦃caller calls receipts final chunks⦄ (runtime : Bytes) (s : Storage.State)
      (peers : World.Calls.Ledger Accounts) (op : Opening),
    let j := Creation.activate caller runtime s peers op
    Timeline P caller calls j receipts final chunks → src.setup caller j chunks →
      Archive caller j.ledger.code src.code src.base j receipts chunks

theorem history
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (world : WithServices boot code plan ctor slots pairs safe p events ds gs r w targets codes P)
    (left : Complete L P) (right : Complete R P)
    (selected : Selected targets codes L R x y)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : Consequence x y flow result) :
    History boot code plan ctor slots ds r w targets codes P L R d x y flow result := by
  intro req data runtime s fee peers op calls live made native direct sep cover installed
  obtain ⟨_,_,rfl,_⟩ := cert.installed.deployed made
  obtain ⟨a,b,receipts,final,chunks,initial,ran,path,steps⟩ :=
    world peers op calls live made native direct sep cover installed
  have pins := installed a initial
  obtain ⟨_,_,lx,ry⟩ := selected a a rfl
  obtain ⟨X,hx⟩ := address pins lx
  obtain ⟨Y,hy⟩ := address pins ry
  refine ⟨a,receipts,final,chunks,X,Y,initial,ran,path,hx,hy,?_⟩
  intro apart setupX setupY
  exact every proof derive selected steps (fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩)
    (left runtime s peers op path setupX) (right runtime s peers op path setupY) direct pins hx hy apart

end FormalEVM.IR.Auto.Batch.Asset
