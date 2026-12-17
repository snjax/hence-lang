import FormalEVM.IR.Auto.Batch.Isolation
import FormalEVM.IR.Auto.ServiceUniversal

/-! Lift any fixed-layout compiler certificate to arbitrarily interleaved requests.
    Boundaries carry the entire persistent storage function. The logical history
    contains committed steps. The receipt relation also checks discarded calls. -/
namespace FormalEVM.IR.Auto.Batch.Timed
open EVM World.Execution DSL.Fixed Proof ServiceReplay Coverage

namespace FixedNetwork

variable {σ : Type}

inductive Path (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (encode : σ → List Nat) (ready : σ → Storage.State → Prop) :
    σ → List RecordedCall → σ → Prop where
  | nil {s} : Path router ds groups encode ready s [] s
  | cons {s t z} {q : RecordedCall} {qs} :
      ready s q.before → Exact (encode s) q.before →
      Coverage.StrictStep router ds groups encode q.entry s q.frame q.receipt t →
      ready t q.atExit → Exact (encode t) q.atExit →
      Path router ds groups encode ready (if q.keep then t else s) qs z →
      Path router ds groups encode ready s (q::qs) z

variable {ctor : Constructor σ} {plan : Plan} {init rt : Bytes}
    {encode : σ → List Nat} {inv : σ → Prop} {ready : σ → Storage.State → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint σ)}
    {groups : List (Group σ)} {s last : Storage.State} {owner : World.Address}
    {qs : List RecordedCall} {start a b : σ}

theorem Path.history (steps : Path router ds groups encode ready a qs b)
    (past : History ds start a) : History ds start b := by
  induction steps with
  | nil => exact past
  | cons _ _ step _ _ _ ih =>
    apply ih
    split
    · exact step.step.advance past
    · exact past

theorem audit (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (record : Recorded rt owner (fun _ _ => True) s qs last)
    (rep : ready a s) (slots : Exact (encode a) s) :
    ∃ b, Path router ds groups encode ready a qs b ∧ ready b last ∧ Exact (encode b) last := by
  induction record generalizing a with
  | nil => exact ⟨_,.nil,rep,slots⟩
  | @cons st q qs last _ img _ same ran _ ih =>
    have pre : ready a q.before := v.closed.openTxn rep same
    have exactPre : Exact (encode a) q.before := same.trans slots
    have code := img.image
    rw [img.direct] at code
    obtain ⟨t,step,_,post⟩ := v.runtime.strictNext v.supplied v.closed
      ⟨code,pre⟩ ⟨img.direct,rfl⟩ ran
    have exit : Exact (encode t) q.atExit ∧ q.receipt.finish q.entry = q.receipt.pending := by
      unfold RecordedCall.atExit
      cases step.step with
      | abort failed back =>
        rw [back]
        exact ⟨exactPre,q.receipt.rollback _ failed⟩
      | commit _ _ _ _ _ _ _ output change _ =>
        exact ⟨exactPre.after v.width change,by simp [World.Attempt.finish,output,World.Exit.success]⟩
    have carry : ready (if q.keep then t else a) q.after ∧
        Exact (encode (if q.keep then t else a)) q.after := by
      unfold RecordedCall.after
      rw [exit.2]
      split
      · exact ⟨post,exit.1⟩
      · exact ⟨pre,exactPre⟩
    obtain ⟨b,path,final,exactFinal⟩ := ih carry.1 carry.2
    exact ⟨b,.cons pre exactPre step post exit.1 path,final,exactFinal⟩

theorem Path.reentry
    (h : Path router ds groups encode ready a qs b) :
    ∀ q ∈ qs, Reentry ds groups q.entry q.frame q.receipt := by
  induction h with
  | nil => simp
  | cons _ _ step _ _ _ ih =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact step.reentry
    · exact ih _ tail

def spec (init : Bytes) (plan : Plan) (ctor : Constructor σ) (encode : σ → List Nat)
    (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (ready : σ → Storage.State → Prop) : ServiceRoots.Interface Unit where
  valid _ := True
  allowed _ _ _ := True
  result _ d calls last := ∃ r : Creation.Request, ∃ data a b,
    r.addr = d.target ∧ d.init = init ++ data ∧
    Creation.run d.init r = .created d.image d.post d.paid ∧
    invoke ctor r (decode plan.types.length data) = .done a ∧ inv a ∧
    Exact (encode a) d.post ∧ Path router ds groups encode ready a calls b ∧
    ready b last ∧ Exact (encode b) last ∧ History ds a b ∧
    ∀ q ∈ calls, Reentry ds groups q.entry q.frame q.receipt

def Origin (init rt : Bytes) (d : Bundle.Item) : Prop :=
  ∃ r : Creation.Request, ∃ data,
    r.addr = d.target ∧ d.init = init ++ data ∧
    Creation.run d.init r = .created d.image d.post d.paid ∧ d.image = rt

theorem rule (v : Certified init rt plan ctor encode inv router events ds groups ready)
    {d : Bundle.Item} (origin : Origin init rt d) :
    (spec init plan ctor encode inv router ds groups ready).Rule d := by
  intro _ _ qs last record
  obtain ⟨r,data,addr,eq,made,image⟩ := origin
  have deployed := made
  rw [eq] at deployed
  obtain ⟨_,_,_,a,run,slots,valid,good⟩ := v.constructor.deployed deployed
  rw [image] at record
  obtain ⟨b,path,post,final⟩ := audit v record (v.establish good slots.fits valid) slots
  exact ⟨r,data,a,b,addr,eq,made,run,good,slots,path,post,final,path.history .nil,path.reentry⟩


def checks (spec : ServiceRoots.Interface Unit) (valid : spec.valid ())
    (allowed : ∀ j f, spec.allowed () j f) : ServiceRoots.Checks spec where
  scope _ := ()
  separate _ := true
  admit _ _ := true
  valid _ := valid
  allowed _ _ := allowed _ _

def Journals (init : Bytes) (plan : Plan) (ctor : Constructor σ) (encode : σ → List Nat)
    (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (ready : σ → Storage.State → Prop) (roots network : List Bundle.Item) (j : State) : Prop :=
  let c := checks (spec init plan ctor encode inv router ds groups ready) trivial (fun _ _ => trivial)
  ∀ xs, ServiceRoots.Admits network (fun _ _ => True) World.Execution.Coverage.Ordinary j xs →
    ∃ qs k, driveJournal j xs = some (qs,k) ∧
      qs.map (fun q => (q.frame,q.keep)) = xs.map (fun i => (i.frame,i.keep)) ∧
      k.ledger.code = j.ledger.code ∧
      (∀ q ∈ qs, q.frame.codeAt = q.frame.owner ∧ World.Execution.Coverage.Network q.entry q.frame) ∧
      c.Projected roots network j xs qs k

def Deployments (init rt : Bytes) (plan : Plan) (ctor : Constructor σ) (encode : σ → List Nat)
    (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ)) (groups : List (Group σ))
    (ready : σ → Storage.State → Prop) : Prop :=
  Isolation init rt (ds.map Endpoint.header) ∧
  ∀ {roots network : List Bundle.Item} {j : State},
    Bundle.Installed network j →
    (∀ d ∈ network, ServiceNetwork d network j World.Execution.Coverage.Ordinary) →
    roots ⊆ network → (∀ d ∈ roots, Origin init rt d) →
    Journals init plan ctor encode inv router ds groups ready roots network j

theorem deployments (v : Certified init rt plan ctor encode inv router events ds groups ready) :
    Deployments init rt plan ctor encode inv router ds groups ready := by
  refine ⟨Timed.Lifetime.isolation v.lifetime, ?_⟩
  intro roots network j installed linked subset made xs fit
  let c := checks (spec init plan ctor encode inv router ds groups ready) trivial (fun _ _ => trivial)
  let policy : ServiceRoots.Checks.DomainRule c := ⟨fun _ _ => True,fun _ _ => trivial⟩
  have domain := fit.mapDomain (after := c.ReachableDomain policy roots)
    (fun _ _ _ _ _ _ _ => trivial)
  obtain ⟨qs,k,ran,ordered,code,_,all,projected⟩ :=
    c.universal policy installed linked subset (fun d m => rule v (made d m)) domain
  exact ⟨qs,k,ran,ordered,code,all,projected (fun _ _ => trivial)⟩

end FixedNetwork
end FormalEVM.IR.Auto.Batch.Timed
