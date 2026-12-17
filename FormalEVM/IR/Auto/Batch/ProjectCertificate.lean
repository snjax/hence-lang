import FormalEVM.IR.Auto.Batch.ProjectNetwork
import FormalEVM.IR.Auto.Batch.PairBootstrap

/-! Compose independent DSL certificates on one installed world and one
    journal. The history fixes only the opening state. Future transactions
    are arbitrary inputs to the executable admission test. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed DSL.Fixed
attribute [local irreducible] World.Execution.run step

abbrev Audit := State → Bundle.Item → List Bundle.Item → List ServiceReplay.Request →
    List RecordedCall → State → Prop

def combine (a b : Audit) : Audit :=
  fun j item net xs qs k => a j item net xs qs k ∧ b j item net xs qs k

def Applies (init rt : Bytes) (peers : Images) (roles : List (Nat × Address))
    (txs : List Transaction) (audit : Audit) : Prop :=
  ∀ {d : Start} {s fee}, locate ((init,rt)::peers) txs = some d →
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee →
    let j := Creation.activate d.request.addr rt s d.peers {}
    let item := client d init rt s fee
    let net := plan ((init,rt)::peers) roles j item
    Ready ((init,rt)::peers) roles j item → FixedNetwork.Origin init rt item →
    ∀ {xs qs k}, ServiceRoots.Admits net (fun _ _ => True) World.Execution.Coverage.Ordinary j xs →
      driveJournal j xs = some (qs,k) → audit j item net xs qs k

variable {init rt boot code : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {a b : Audit} {σ : Type} {guarded : Bool}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {i : Nat} {x : Address}

theorem Applies.both (left : Applies init rt peers roles txs a)
    (right : Applies init rt peers roles txs b) : Applies init rt peers roles txs (combine a b) := by
  intro d s fee found made j entry net ready origin xs qs k fit ran
  exact ⟨left found made ready origin fit ran,right found made ready origin fit ran⟩

def main (boot code : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) : Audit := fun j item net xs qs k =>
  let c := PairNetwork.checks boot p0 ctor slots pairs safe p events ds gs r w true
  item.image = code ∧ (c.separate (ServiceRoots.Checks.footprint item.target qs) = true →
    c.Projected [item] net j xs qs k)

theorem clientRule (cert : PairCertificate init rt p0 ctor slots pairs safe p events ds gs r w true) :
    Applies init rt peers roles txs (main init rt p0 ctor slots pairs safe p events ds gs r w) := by
  intro d s fee found made j entry net ready origin xs qs k fit ran
  let item := client d init rt s fee
  have domain := fit.mapDomain (after := PairNetwork.Inputs true [item])
    (fun _ _ _ off => by contradiction)
  obtain ⟨rs,last,played,_,_,_,_,proof⟩ := (PairNetwork.deployments cert
    (by intro h; contradiction)).2 ready.installed ready.linked
    (show [item] ⊆ _ by simp [plan,item,entry]) (by simpa [item] using origin) xs domain
  cases Option.some.inj (played.symm.trans ran)
  exact ⟨rfl,fun h => proof (by simpa [item] using h)⟩

def provider (images : Images) (txs : List Transaction) (i : Nat) (x : Address)
    (boot code : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (guarded : Bool := true) : Audit := fun j _ net xs qs k =>
  let item := roleItem images j (i,x)
  item.image = code ∧ Bootstrap.Final boot code p0 ctor slots pairs safe p events ds gs r w guarded
    (Bootstrap.before x txs) item net j xs qs k

theorem providerRule (cert : PairCertificate boot code p0 ctor slots pairs safe p events ds gs r w guarded)
    (localProof : guarded = false → IR.Auto.Coverage.localRows gs = true)
    (safeImage : guarded = false → Unlocked.image code = true)
    (quiet : World.Execution.Coverage.localOnly code = true)
    (hit : ((init,rt)::peers)[i]? = some (boot,code)) (mem : (i,x) ∈ roles)
    (active : Bootstrap.starts i x txs = true) :
    Applies init rt peers roles txs (provider ((init,rt)::peers) txs i x boot code p0 ctor
      slots pairs safe p events ds gs r w guarded) := by
  intro d s fee found made j entry net ready origin xs qs k fit ran
  unfold locate at found
  obtain ⟨ne,_,hist⟩ := Bootstrap.created found active hit
  refine ⟨role_image hit,Bootstrap.result cert localProof quiet ready.installed ready.linked
    (role_mem mem) ?_ (role_image hit) ?_ fit ran⟩
  · rw [role_post]
    simpa only [roleItem,peer,j,Creation.activate,Opening.enter,ite_eq_right (Ne.symm ne)] using hist
  · intro off
    simp [Unlocked.check,role_image hit,safeImage off,j,Creation.activate,Opening.enter]

def available (images : Images) (roles : List (Nat × Address)) (txs : List Transaction) : Bool :=
  (locate images txs).any (check images roles)

def Certified (init rt : Bytes) (peers : Images) (roles : List (Nat × Address))
    (txs : List Transaction) (audit : Audit) : Prop :=
  ∃ d s fee, locate ((init,rt)::peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    let j := Creation.activate d.request.addr rt s d.peers {}
    let item := client d init rt s fee
    let net := plan ((init,rt)::peers) roles j item
    Ready ((init,rt)::peers) roles j item ∧
    ∀ xs, ServiceRoots.admission net j xs = true →
      ∃ qs k, driveJournal j xs = some (qs,k) ∧
        qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
        k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed net qs k ∧
        (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ World.Execution.Coverage.Network q.entry q.frame) ∧
        audit j item net xs qs k

theorem certify (ok : available ((init,rt)::peers) roles txs = true)
    (rule : Applies init rt peers roles txs a) : Certified init rt peers roles txs a := by
  unfold available at ok
  cases found : locate ((init,rt)::peers) txs with
  | none => simp [found] at ok
  | some d =>
    obtain ⟨s,fee,made,ready,origin⟩ := linked found (by simpa [found] using ok)
    refine ⟨d,s,fee,found,made,ready,?_⟩
    intro xs admit
    have fit := (ready.decides xs).mp admit
    obtain ⟨qs,k,ran,order,stable,seen,all,_⟩ :=
      ServiceRoots.certify ready.installed ready.linked (fun _ m => m) _ xs fit
    have direct := (ServiceRoots.Checks.entries (after := fun _ _ => True) fit ran (fun _ _ => trivial)).2
    exact ⟨qs,k,ran,order,stable,seen,(fun q m => ⟨direct q m,(all q m).2⟩),rule found made ready origin fit ran⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
