import FormalEVM.IR.Auto.Batch.PairResults
import FormalEVM.IR.Auto.Batch.PairExternalLP
import FormalEVM.IR.Auto.Batch.PairInventory

/-! Use the same transaction history for two reserves and externally issued
LP shares. Each ledger has its own base slot, code and initialization proof. -/
namespace FormalEVM.IR.Auto.Batch.Asset
open EVM DSL.Fixed World.Execution FrameProof Coverage Timed Timed.Calls PairHistory

abbrev TripleRule (σ : Type) := σ → World.Frame → Transcript → σ →
  World.Address → World.Address → World.Address → Nat → Nat → Nat → State → State → Prop

def TripleConsequence (x y lp : σ → Nat) (flow : Rule σ) (result : TripleRule σ) :=
  ∀ ⦃s f tr b X Y Z bx byY bz opening closing⦄, flow s f tr b →
    x s = X.val → y s = Y.val → lp s = Z.val → X ≠ Y → X ≠ Z → Y ≠ Z →
    (Used X tr → Recorded bx opening closing f.owner X tr) →
    (Used Y tr → Recorded byY opening closing f.owner Y tr) →
    (Used Z tr → Recorded bz opening closing f.owner Z tr) →
    f.sender ≠ f.owner → result s f tr b X Y Z bx byY bz opening closing

theorem liquidity {x y lp supply : σ → Nat} {side : LiquiditySide} :
    TripleConsequence x y lp (LiquidityFlow side x y lp supply) (LiquidityResult side x y lp supply) := by
  intro s f tr b X Y Z bx byY bz opening closing flow hx hy hz xy xz yz left right third user
  obtain ⟨l,r,t⟩ := liquidityUsed flow hx hy hz
  exact liquidityResult flow hx hy hz xy xz yz user (left l) (right r) (third t)

theorem inventory {x y lp supply : σ → Nat} :
    TripleConsequence x y lp (InventoryFlow x y lp supply) (InventoryResult x y lp supply) := by
  intro s f tr b X Y Z bx byY bz opening closing flow hx hy hz xy xz yz left right third user
  obtain ⟨l,r,t⟩ := inventoryUsed flow hx hy hz
  exact inventoryResult flow hx hy hz xy xz yz user (left l) (right r) (third t)

def TripleSelected (targets : σ → List Nat) (codes : List Bytes) (L R T : Source) (x y lp : σ → Nat) :=
  ∀ a s, targets s = targets a →
    x s = x a ∧ y s = y a ∧ lp s = lp a ∧ (x a,L.code) ∈ (targets a).zip codes ∧
    (y a,R.code) ∈ (targets a).zip codes ∧ (lp a,T.code) ∈ (targets a).zip codes

def TripleSettlement (slots : σ → List Nat) (L R T : Source) (X Y Z : World.Address)
    (x y lp : σ → Nat) (flow : Rule σ) (result : TripleRule σ)
    (opening : State) (f : World.Frame) (o : Outcome) :=
  ∃ a b tr, x a = X.val ∧ y a = Y.val ∧ lp a = Z.val ∧
    Fits slots a (project opening f.owner) ∧ Fits slots b (project o.pending f.owner) ∧
    flow a f tr b ∧ (f.sender ≠ f.owner → result a f tr b X Y Z L.base R.base T.base opening o.pending)

variable {σ : Type} {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {P : Remote.EffectLaw}
    {d : Endpoint σ} {header : Header} {x y lp : σ → Nat} {flow : Rule σ}
    {result : TripleRule σ} {targets : σ → List Nat} {codes : List Bytes}
    {L R T : Source}


def TripleHistory (boot code : Bytes) (plan : Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (ds : List (Endpoint σ)) (r w : List Nat)
    (targets : σ → List Nat) (codes : List Bytes) (P : Remote.EffectLaw) (L R T : Source)
    (d : Endpoint σ) (x y lp : σ → Nat) (flow : Rule σ) (result : TripleRule σ)
    (domain : Domain) (xy xz yz : Bool) :=
  ∀ {request : Creation.Request} {data runtime : Bytes} {s : Storage.State} {fee : Nat}
      (peers : World.Calls.Ledger Accounts) (op : Opening) (calls : List Invocation),
    Creation.run (boot ++ data) request = .created runtime s fee →
    World.Calls.precompile request.addr = false →
    (∀ i ∈ calls, Direct request.addr i.frame) →
    domain.Allows ds r w calls →
    (∀ a, invoke ctor request (decode plan.types.length data) = .done a →
      Remote.pins (fun x => if x = request.addr then code else peers.code x) (targets a) codes = true) →
    let start := Creation.activate request.addr runtime s peers op
    ∃ a receipts final chunks X Y Z, invoke ctor request (decode plan.types.length data) = .done a ∧
      series calls start = some (receipts,final) ∧
      Timeline P request.addr calls start receipts final chunks ∧
      x a = X.val ∧ y a = Y.val ∧ lp a = Z.val ∧
      ((xy = false → X ≠ Y) → (xz = false → X ≠ Z) → (yz = false → Y ≠ Z) → L.setup request.addr start chunks →
        R.setup request.addr start chunks → T.setup request.addr start chunks →
        Every d (TripleSettlement slots L R T X Y Z x y lp flow result) start calls receipts)


theorem tripleHistory
    {domain : Domain} {xy xz yz : Bool}
    (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w)
    (world : WithServices boot code plan ctor slots pairs safe p events ds gs r w targets codes P)
    (left : Complete L P) (right : Complete R P) (third : Complete T P)
    (selected : TripleSelected targets codes L R T x y lp)
    (proof : PairHistory.Flow ds slots pairs d header flow)
    (derive : TripleConsequence x y lp flow result)
    (scope : domain.Valid ds r w) (apartXY : Distinct ctor x y xy)
    (apartXZ : Distinct ctor x lp xz) (apartYZ : Distinct ctor y lp yz) :
    TripleHistory boot code plan ctor slots ds r w targets codes P L R T d x y lp flow result domain xy xz yz := by
  intro req data runtime s fee peers op calls made native direct inputs installed
  obtain ⟨live,sep,cover⟩ := scope.cover inputs
  obtain ⟨_,_,rfl,_⟩ := cert.installed.deployed made
  obtain ⟨a,b,receipts,final,chunks,initial,ran,path,steps⟩ :=
    world peers op calls live made native direct sep cover installed
  have pins := installed a initial
  obtain ⟨_,_,_,lx,ry,tz⟩ := selected a a rfl
  obtain ⟨X,hx⟩ := address pins lx
  obtain ⟨Y,hy⟩ := address pins ry
  obtain ⟨Z,hz⟩ := address pins tz
  refine ⟨a,receipts,final,chunks,X,Y,Z,initial,ran,path,hx,hy,hz,?_⟩
  intro hxy hxz hyz setupX setupY setupZ
  have xy := apartXY.resolve initial hx hy hxy
  have xz := apartXZ.resolve initial hx hz hxz
  have yz := apartYZ.resolve initial hy hz hyz
  have books : Books [L,R,T] req.addr (Creation.activate req.addr runtime s peers op).ledger.code
      (Creation.activate req.addr runtime s peers op) receipts chunks := by
    intro src mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact left runtime s peers op path setupX
    · exact right runtime s peers op path setupY
    · exact third runtime s peers op path setupZ
  apply every proof steps (fun _ _ h => ⟨h.2,h.1.1.2.1.1⟩) books direct pins
  intro t z f tr j o same fit post rule paid
  obtain ⟨xs,ys,zs,addrX,addrY,addrZ⟩ := selected a t same
  rw [hx] at addrX
  rw [hy] at addrY
  rw [hz] at addrZ
  exact ⟨t,z,tr,xs.trans hx,ys.trans hy,zs.trans hz,fit,post,rule,
    derive rule (xs.trans hx) (ys.trans hy) (zs.trans hz) xy xz yz
      (paid L (by simp) X addrX) (paid R (by simp) Y addrY) (paid T (by simp) Z addrZ)⟩

end FormalEVM.IR.Auto.Batch.Asset
