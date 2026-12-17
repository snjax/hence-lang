import FormalEVM.IR.Auto.Batch.ProjectCertificate

/-! Discharge admission and key separation for a complete concrete replay.
    Only the executable footprint needs to be evaluated. The DSL model,
    its invariant and its certificate may be noncomputable. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed DSL.Fixed
attribute [local irreducible] World.Execution.run step driveJournal

abbrev Test := Bundle.Item → List RecordedCall → Bool

def join (left right : Test) : Test := fun item qs => left item qs && right item qs

def Resolves (test : Test) (a b : Audit) :=
  ∀ {j item net xs qs k}, test item qs = true → a j item net xs qs k → b j item net xs qs k

variable {init rt boot code : Bytes} {peers images : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {a b a' b' : Audit} {σ : Type} {guarded : Bool}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x : Address} {left right test : Test}

theorem Resolves.both (l : Resolves left a a') (r : Resolves right b b') :
    Resolves (join left right) (combine a b) (combine a' b') := by
  intro j item net xs qs k h proof
  obtain ⟨lh,rh⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨l lh proof.1,r rh proof.2⟩

def keysAt (ds : List (Endpoint σ)) (r w : List Nat) (x : Address) (fs : List Frame)
    (qs : List RecordedCall) :=
  PairScope.check (fun k => LP.limit k.1 k.2)
    (PairNetwork.keys ds r w (fs ++ ServiceRoots.Checks.footprint x qs))

def clientKeys (ds : List (Endpoint σ)) (r w : List Nat) : Test :=
  fun item => keysAt ds r w item.target []

def providerKeys (txs : List Transaction) (x : Address) (ds : List (Endpoint σ))
    (r w : List Nat) : Test := fun _ => keysAt ds r w x (Bootstrap.before x txs)

def clientResult (boot code : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) : Audit := fun j item net xs qs k =>
  let c := PairNetwork.checks boot p0 ctor slots pairs safe p events ds gs r w true
  item.image = code ∧ c.Projected [item] net j xs qs k

def providerResult (images : Images) (txs : List Transaction) (i : Nat) (x : Address)
    (boot code : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit := fun j _ net xs qs k =>
  let item := roleItem images j (i,x)
  let c := PairNetwork.checks boot p0 ctor slots pairs safe p events ds gs r w guarded
  let fs := Bootstrap.before x txs
  item.image = code ∧ (Bootstrap.combine c fs (Bootstrap.covered fs)).Projected [item] net j xs qs k

theorem resolveClient : Resolves (clientKeys ds r w)
    (main boot code p0 ctor slots pairs safe p events ds gs r w)
    (clientResult boot code p0 ctor slots pairs safe p events ds gs r w) :=
  fun h proof => ⟨proof.1,proof.2 h⟩

theorem resolveProvider : Resolves (providerKeys txs x ds r w)
    (provider images txs i x boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (providerResult images txs i x boot code p0 ctor slots pairs safe p events ds gs r w guarded) :=
  fun h proof => ⟨proof.1,proof.2 h⟩

def suffix : List Transaction → List Transaction
  | [] => []
  | t :: ts => if t.deploy == some 0 then ts else suffix ts

def input (t : Transaction) : ServiceReplay.Request := {toInvocation := setup t}

def matchesReceipt (t : Transaction) (q : RecordedCall) : Bool :=
  let o := q.receipt
  let storage := o.pending.ledger.state
  let gross := t.limit - o.gasLeft
  t.deploy.isNone && decide (q.frame = (input t).frame) && q.keep &&
    decide ((input t).limit = t.limit) && decide (o.exit = t.result) &&
    decide (o.observed.map child = t.children) && decide (storage.logs = t.logs) &&
    decide (gross - EVM.Storage.cappedRefund gross storage.refund = t.used)

def receipts (ts : List Transaction) (qs : List RecordedCall) : Bool :=
  ts.length == qs.length && (ts.zipWith matchesReceipt qs).all id

def replay (init rt : Bytes) (peers : Images) (roles : List (Nat × Address))
    (txs : List Transaction) (test : Test) : Bool :=
  let images := (init,rt)::peers
  match locate images txs with
  | none => false
  | some d =>
    match Creation.run (init ++ d.tx.input) d.request with
    | .created code s fee =>
      let j := Creation.activate d.request.addr code s d.peers {}
      let item := client d init code s fee
      let net := plan images roles j item
      let ts := suffix txs
      match driveJournal j (ts.map input) with
      | none => false
      | some (qs,_) => ServiceRoots.checkRoots net (fun _ _ => true) qs &&
          receipts ts qs && test item qs
    | _ => false

def Replayed (init rt : Bytes) (peers : Images) (roles : List (Nat × Address))
    (txs : List Transaction) (audit : Audit) : Prop :=
  ∃ d s fee, locate ((init,rt)::peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    let j := Creation.activate d.request.addr rt s d.peers {}
    let item := client d init rt s fee
    let net := plan ((init,rt)::peers) roles j item
    let xs := (suffix txs).map input
    Ready ((init,rt)::peers) roles j item ∧ ServiceRoots.admission net j xs = true ∧
    ∃ qs k, driveJournal j xs = some (qs,k) ∧ receipts (suffix txs) qs = true ∧
      audit j item net xs qs k

theorem recorded (cert : Certified init rt peers roles txs a)
    (ok : replay init rt peers roles txs test = true) (resolve : Resolves test a b) :
    Replayed init rt peers roles txs b := by
  obtain ⟨d,s,fee,found,made,ready,any⟩ := cert
  let xs := (suffix txs).map input
  simp only [replay,found,made] at ok
  cases ran : driveJournal (Creation.activate d.request.addr rt s d.peers {}) ((suffix txs).map input) with
  | none => simp only [ran,Bool.false_eq_true] at ok
  | some out =>
    obtain ⟨qs,k⟩ := out
    simp only [ran,Bool.and_eq_true] at ok
    obtain ⟨⟨roots,seen⟩,keys⟩ := ok
    have adm := (ready.decides xs).mpr
      (ServiceRoots.checkRoots.sound (fun _ => trivial) ran roots)
    obtain ⟨rs,last,played,_,_,_,_,proof⟩ := any xs adm
    cases Option.some.inj (played.symm.trans ran)
    exact ⟨d,s,fee,found,made,ready,adm,_,_,ran,seen,resolve keys proof⟩

theorem complete (start : available ((init,rt)::peers) roles txs = true)
    (rule : Applies init rt peers roles txs a)
    (pass : replay init rt peers roles txs test = true) (resolve : Resolves test a b) :
    Certified init rt peers roles txs a ∧ Replayed init rt peers roles txs b :=
  let cert := certify start rule
  ⟨cert, recorded cert pass resolve⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
