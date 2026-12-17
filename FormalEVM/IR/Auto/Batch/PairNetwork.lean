import FormalEVM.IR.Auto.Batch.FixedNetwork
import FormalEVM.IR.Auto.Batch.PairExecuted

/-! Infer one finite allowance domain per instance from all reached frames.
    Provider and client certificates use the same journal. A discarded
    receipt carries a checked tentative state but cannot advance the model. -/
namespace FormalEVM.IR.Auto.Batch.PairNetwork
open EVM World.Execution DSL.Fixed Proof ServiceReplay Coverage PairHistory

variable {σ : Type} {guarded : Bool}
    {boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop}
    {p : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {gs : List (Group σ)} {r w : List Nat} {live : LP.Scope}

def gate (guarded : Bool) : Domain :=
  fun j f => guarded = false → ¬ Gate.locked j f.owner

inductive Path (ready : σ → Storage.State → Prop) (step : RecordedCall → σ → σ → Prop) :
    σ → List RecordedCall → σ → Prop where
  | nil {a} : Path ready step a [] a
  | cons {q : RecordedCall} {qs a b z} :
      ready a q.before → step q a b → ready b q.atExit →
      Path ready step (if q.keep then b else a) qs z → Path ready step a (q::qs) z

theorem Path.reentry {a b : σ} {qs : List RecordedCall} {ready : σ → Storage.State → Prop}
    (h : Path ready (fun q x y => PairHistory.ReceiptAt guarded p events slots
      pairs ds gs q.entry x q.frame q.receipt y) a qs b) :
    ∀ q ∈ qs, Reentry ds gs q.entry q.frame q.receipt := by
  induction h with
  | nil => simp
  | cons _ step _ _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact step.classified.reentry step.actual
    · exact ih _ tail

def spec (boot : Bytes) (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (r w : List Nat) (guarded : Bool) : ServiceRoots.Interface LP.Scope where
  valid := LP.Separate
  allowed scope j f := gate guarded j f ∧ Covers ds r w scope f
  result scope d calls last := ∃ req : Creation.Request, ∃ data a b,
    req.addr = d.target ∧ d.init = boot ++ data ∧
    Creation.run d.init req = .created d.image d.post d.paid ∧
    Timed.invoke ctor req (decode plan.types.length data) = .done a ∧
    Timed.Exact (slots a) d.post ∧ safe a ∧ pairs a = (fun _ _ => 0) ∧
    Path (Ready scope slots pairs safe)
      (fun q x y => ReceiptAt guarded p events slots pairs ds (groups gs r w)
        q.entry x q.frame q.receipt y) a calls b ∧
    Ready scope slots pairs safe b last ∧ History ds a b ∧
    ∀ q ∈ calls, Reentry ds (groups gs r w) q.entry q.frame q.receipt

theorem audit (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true)
    {s last : Storage.State} {owner : World.Address} {calls : List RecordedCall} {a x : σ}
    (sep : LP.Separate live)
    (record : Recorded code owner (fun j f => gate guarded j f ∧ Covers ds r w live f) s calls last)
    (rep : Ready live slots pairs safe x s) (past : History ds a x) :
    ∃ b, Path (Ready live slots pairs safe)
      (fun q u v => ReceiptAt guarded p events slots pairs ds (groups gs r w)
        q.entry u q.frame q.receipt v) x calls b ∧
      Ready live slots pairs safe b last ∧ History ds a b := by
  induction record generalizing x with
  | nil => exact ⟨_,.nil,rep,past⟩
  | @cons st q qs last _ img allowed same ran _ ih =>
    have pre := rep.same same
    obtain ⟨classify,effect⟩ := dispatch cert policy allowed.1 img.image img.native img.direct pre allowed.2
    obtain ⟨t,change,post⟩ := close cert sep pre (effect _ ran)
    have settled : q.receipt.finish q.entry = q.receipt.pending := by
      cases change with
      | abort failed back => exact (q.receipt.rollback _ failed).trans back.symm
      | commit _ _ _ _ _ _ _ output _ _ => simp [World.Attempt.finish,output,World.Exit.success]
    have carry : Ready live slots pairs safe (if q.keep then t else x) q.after ∧
        History ds a (if q.keep then t else x) := by
      unfold RecordedCall.after
      rw [settled]
      split
      · exact ⟨post,change.advance past⟩
      · exact ⟨pre,past⟩
    obtain ⟨b,path,final,history⟩ := ih carry.1 carry.2
    exact ⟨b,.cons pre ⟨ran,classify,change⟩ post path,final,history⟩

theorem rule (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (policy : guarded = false → localRows gs = true) {d : Bundle.Item}
    (origin : Timed.FixedNetwork.Origin boot code d) :
    (spec boot plan ctor slots pairs safe p events ds gs r w guarded).Rule d := by
  intro scope sep calls last record
  obtain ⟨req,data,addr,eq,run,image⟩ := origin
  have deployed := run
  rw [eq] at deployed
  obtain ⟨_,_,_,a,source,exactSlots,valid,good,zero⟩ := cert.installed.deployed deployed
  have ready : Ready scope slots pairs safe a d.post :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < modulus)⟩
  rw [image] at record
  obtain ⟨b,path,final,history⟩ := audit cert policy sep record ready .nil
  exact ⟨req,data,a,b,addr,eq,run,source,exactSlots,good,zero,path,final,history,path.reentry⟩

def keys (ds : List (Endpoint σ)) (r w : List Nat) (fs : List World.Frame) :=
  fs.flatMap (PairScope.keys ds r w)

theorem includes {fs : List World.Frame} {f : World.Frame} (mem : f ∈ fs) :
    Covers ds r w (PairScope.scope (keys ds r w fs)) f :=
  PairScope.includes fun _ hk => List.mem_flatMap.mpr ⟨f,mem,hk⟩

def checks (boot : Bytes) (plan : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (r w : List Nat) (guarded : Bool) :
    ServiceRoots.Checks (spec boot plan ctor slots pairs safe p events ds gs r w guarded) where
  scope fs := PairScope.scope (keys ds r w fs)
  separate fs := PairScope.check (fun k => LP.limit k.1 k.2) (keys ds r w fs)
  admit fs j f := (guarded || j.ledger.state.transient f.owner 0 == 0) && decide (f ∈ fs)
  valid h := PairScope.separate h
  allowed := by
    intro fs j f h
    obtain ⟨g,mem⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,includes (of_decide_eq_true mem)⟩
    intro off busy
    simp [off] at g
    exact busy g

def policy : ServiceRoots.Checks.DomainRule
    (checks boot plan ctor slots pairs safe p events ds gs r w guarded) where
  ambient := gate guarded
  covers mem g := ⟨g,includes mem⟩

def Inputs (guarded : Bool) (roots : List Bundle.Item) : Domain :=
  fun u f => guarded = false → ∀ ⦃v g⦄, World.Execution.Coverage.Descendant u f v g →
    g.owner ∈ Bundle.sites roots → ¬ Gate.locked v g.owner

/-- The scope depends on actual request bytes. The installed peers do not
    need to belong to a registry for the callback guarantee. -/
def Separated (ds : List (Endpoint σ)) (r w : List Nat) (calls : List Invocation) :=
  LP.Separate (PairScope.scope (PairScope.collect ds r w calls))

theorem isolation (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (onlyLocal : guarded = false → localRows gs = true) :
    Isolation boot code (ds.map Endpoint.header) (Separated ds r w) := by
  intro request data runtime s fee peers op calls receipts final made native direct sep ran
  obtain ⟨_,_,image,_,_,_,_,_,_,path,_⟩ :=
    cert.executed made native direct sep PairScope.covers ran onlyLocal
  exact ⟨image,isolatedSeries (fun h => h.classified.reentry h.actual) path⟩

def Deployments (boot code : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop)
    (p : Bucket.Plan) (events : List Event) (ds : List (Endpoint σ)) (gs : List (Group σ))
    (r w : List Nat) (guarded : Bool := true) : Prop :=
  Isolation boot code (ds.map Endpoint.header) (Separated ds r w) ∧
  let c := checks boot plan ctor slots pairs safe p events ds gs r w guarded
  ∀ {roots network : List Bundle.Item} {j : State},
    Bundle.Installed network j →
    (∀ d ∈ network, ServiceNetwork d network j World.Execution.Coverage.Ordinary) →
    roots ⊆ network → (∀ d ∈ roots, Timed.FixedNetwork.Origin boot code d) →
    ∀ xs, ServiceRoots.Admits network (Inputs guarded roots) World.Execution.Coverage.Ordinary j xs →
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      k.ledger.code = j.ledger.code ∧ ServiceNetwork.Observed network qs k ∧
      (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ World.Execution.Coverage.Network q.entry q.frame) ∧
      ((∀ d ∈ roots, c.separate (ServiceRoots.Checks.footprint d.target qs) = true) →
        c.Projected roots network j xs qs k)

theorem deployments (cert : PairCertificate boot code plan ctor slots pairs safe p events ds gs r w guarded)
    (onlyLocal : guarded = false → localRows gs = true) :
    Deployments boot code plan ctor slots pairs safe p events ds gs r w guarded := by
  refine ⟨isolation cert onlyLocal, ?_⟩
  intro c roots network j installed linked subset made xs fit
  have domain := fit.mapDomain (after := c.ReachableDomain policy roots)
    (fun _ _ h _ _ node own off => h off node own)
  obtain ⟨qs,k,ran,ordered,images,seen,all,proof⟩ :=
    c.universal policy installed linked subset (fun d m => rule cert onlyLocal (made d m)) domain
  exact ⟨qs,k,ran,ordered,images,seen,all,fun sep => proof (fun d m => c.valid (sep d m))⟩

end FormalEVM.IR.Auto.Batch.PairNetwork
