import FormalEVM.Proof.OracleBinding
import FormalEVM.Proof.LibraryCreate

namespace FormalEVM.Proof.OracleClient
open World World.Execution DSL.Forward
open EVM.Deployment (initial)
open Account (vacant publish launch pricedLaunch)
open LibraryClient (Budget Preserved)
set_option maxRecDepth 8500
set_option maxHeartbeats 650000

def Pair (sender : Address) (start : Nat) (lib client : Address) :=
  start + 2 ≤ 2^64 - 1 ∧ EVM.Create.address sender start = lib ∧
  EVM.Create.address sender (start+1) = client ∧ lib ≠ client ∧ sender ≠ lib ∧
  sender ≠ client ∧ 10 < lib.val ∧ 10 < client.val

def Permitted (a b : Address) (f : Frame) := f.codeAt = a ∨ f.codeAt = b

def Receipt (s : Spec) (a b : Address) (r : LibraryABI.Row) (invoice : EVM.Input → EVM.Bill)
    (j : State) (_ : Unit) (f : Frame) (o : Outcome) (_ : Unit) : Prop :=
  o.pending.ledger = j.ledger ∧
    ((f.codeAt = a ∧ o = Pure.expected (invoice (Pure.input f)) j f.gas) ∨
     (f.codeAt = b ∧ Response s a r j f o))

def Lifetime (s : Spec) (a b : Address) (r : LibraryABI.Row)
    (invoice : EVM.Input → EVM.Bill) (j : State) :=
  ∀ calls, (∀ i ∈ calls, Permitted a b i.frame) → ∃ receipts final,
    series calls j = some (receipts,final) ∧
    Explains (fun state _ => Preserved j state) (Receipt s a b r invoice)
      calls j () receipts final () ∧ Preserved j final

variable {a b sender : Address} {j : State} {s : Spec} {lib : DSL.Contract}
  {rt init libRT libInit : Bytes} {sig base total libBase libTotal start : Nat}
  {rs : List LibraryABI.Row} {r : LibraryABI.Row} {early unknown : EVM.Input → Nat}
  {raw src : List Nat}

theorem Implements.history (proof : Implements s a r rt libRT)
    (cert : LibraryABI.Certified lib libInit libRT libBase libTotal early unknown rs)
    (first : Calls.precompile a = false) (second : Calls.precompile b = false)
    (shared : j.ledger.code a = libRT) (client : j.ledger.code b = rt) :
    Lifetime s a b r (LibraryABI.invoice rs early unknown) j := by
  let link := fun state (_ : Unit) => Preserved j state
  have preserves {k u} (eq : link k u) (o : Opening) : link (o.enter k) u := eq
  have one {k u f} (eq : link k u) (allowed : Permitted a b f) :
      ∃ o t, run k f = some o ∧
      Receipt s a b r (LibraryABI.invoice rs early unknown) k u f o t ∧ link o.pending t := by
    have next {p : State} (same : p.ledger = k.ledger) : link p () := by
      change Preserved _ _ at eq ⊢
      unfold Preserved at *
      rwa [same]
    have loaded := (congrFun eq.2.2.2 a).trans shared
    rcases allowed with ha | hb
    · have ran := cert.installed k f (by rwa [ha]) (by rwa [ha])
      have same : (Pure.expected (O := Observation)
          (LibraryABI.invoice rs early unknown (Pure.input f)) k f.gas).pending.ledger = k.ledger := by
        unfold Pure.expected
        split <;> rfl
      exact ⟨_,(),ran,⟨same,.inl ⟨ha,rfl⟩⟩,next same⟩
    · have code := (congrFun eq.2.2.2 b).trans client
      obtain ⟨o,ran,resp⟩ := proof.execute k f (by rwa [hb]) (by rwa [hb]) loaded
      exact ⟨o,(),ran,⟨resp.2.1,.inr ⟨hb,resp⟩⟩,next resp.2.1⟩
  intro calls ok
  have start : link j () := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨receipts,final,⟨⟩,steps,proof,last⟩ := explainSeries
    (linked := link) (step := Receipt s a b r (LibraryABI.invoice rs early unknown))
    (allowed := Permitted a b) @preserves @one start ok
  exact ⟨receipts,final,steps,proof,last⟩

structure Program (raw src : List Nat) (sender : Address) (start : Nat) (a b : Address)
    (init rt libInit libRT : Bytes) (sig base total libBase libTotal : Nat) : Prop where
  derived : Pair sender start a b
  checked : Bound raw src a init rt libInit libRT sig base total libBase libTotal
  deploy : ∀ (l : Calls.Ledger Accounts) (x y : Budget), vacant l a → vacant l b →
    x.funds libBase libTotal → y.funds base total →
    ∃ (k j : State) (s : Spec) (lib : DSL.Contract) (early unknown : EVM.Input → Nat)
        (rs : List LibraryABI.Row) (r : LibraryABI.Row),
      launch libInit l sender a x.gas x.access = some k ∧
      launch init k.ledger sender b y.gas y.access = some j ∧
      j.ledger.code a = libRT ∧ j.ledger.code b = rt ∧
      (DSL.Forward.parse raw).toOption = some s ∧ DSL.BinarySource.Translation src lib ∧
      s.target = lib.name ∧ s.method = r.method.name ∧ r ∈ rs ∧
      LibraryABI.Certified lib libInit libRT libBase libTotal early unknown rs ∧
      Lifetime s a b r (LibraryABI.invoice rs early unknown) j

/-- Both CREATEs and all subsequent receipts follow from the two initial
    images, not from a postulated installation or external response. -/
theorem Bound.program (h : Bound raw src a init rt libInit libRT sig base total libBase libTotal)
    (pair : Pair sender start a b) :
    Program raw src sender start a b init rt libInit libRT sig base total libBase libTotal := by
  refine ⟨pair,h,?_⟩
  intro l x y first second xgas ygas
  obtain ⟨s,lib,early,unknown,rs,r,source,parsed,target,_,method,member,_,_,client,cert,native,proof⟩ :=
    h.checked
  obtain ⟨_,_,_,_,_,_,price,_⟩ := client.verified
  obtain ⟨_,_,_,ab,_,_,_,ob⟩ := pair
  let k := publish l a libRT (initial a.val x.access)
  let j := publish k.ledger b rt (initial b.val y.access)
  have free : vacant k.ledger b := by simp [vacant,k,publish,Ne.symm ab,second.1,second.2]
  have shared : j.ledger.code a = libRT := by simp [j,k,publish,ab]
  have ready : j.ledger.code b = rt := by simp [j,publish]
  have plain : Calls.precompile b = false := by simp [Calls.precompile,Nat.not_le.mpr ob]
  exact ⟨k,j,s,lib,early,unknown,rs,r,pricedLaunch sender cert.creation first xgas,
    pricedLaunch sender price free ygas,shared,ready,source,parsed,target,method,member,cert,
    proof.history cert native plain shared ready⟩

end FormalEVM.Proof.OracleClient
