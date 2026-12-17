import FormalEVM.IR.Auto.Batch.FixedActivation
import FormalEVM.World.GateStatic
import FormalEVM.World.CodeProbe

/-! Static-only edges between a mutable provider and a certified client.
    The provider may use its own storage. Every nested frame, even under
    rollback, sees the same foreign state as on entry to the provider. -/
namespace FormalEVM.World.Execution.Query
open Calls Coverage
attribute [local irreducible] run step

def allowed (n : Nat) := Coverage.opcode n && n != 0xf1 && n != 0xf4
def only (code : Bytes) := scan allowed 0 code

variable {j : State} {p : Process} {f : Frame} {code : Bytes} {o : Outcome}
    {client : Address} {test : Inspection}

private theorem staticEdge (cert : only code = true) (installed : j.ledger.code f.codeAt = code)
    {t : Call} (path : Reached (start j f) p) (move : step p = .enter t) :
    t.child.readOnly = true ∧ t.entry.ledger = p.journal.ledger := by
  have op := current (path.covered (allowed:=allowed) cert installed) rfl
  rw [← path.same.trans installed] at op
  have entry := entered (Gate.localEnter move).1
  have kind : t.msg.kind = .staticCall := by
    have parsed := entry.opcode
    unfold parse at parsed
    unfold image at op
    split at parsed <;> first
      | contradiction
      | simp_all only [allowed, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true]
    rw [← Parsed.call.inj parsed]
  have child := entry.dispatch
  rw [kind,Frame.child] at child
  exact ⟨(congrArg Frame.readOnly (Option.some.inj child)).symm,
    by simp [Ticket.entry,Message.transfer,kind,Ledger.transfer,entry.touch,Journal.touch]⟩

def Snapshot (client : Address) (base : Ledger Accounts) : Inspection :=
  fun s g b => g.readOnly = true ∧ Gate.Intact client base s.ledger ∧ b.pending.ledger = s.ledger

private theorem liftTree {P : Inspection} (tree : Watched P j p o)
    (map : ∀ ⦃s g b⦄, Executed s g b → P s g b → test s g b) : Watched test j p o := by
  induction tree with
  | next move _ ih => exact .next move ih
  | halt stop => exact .halt stop
  | enter move ran ok _ _ child rest => exact .enter move ran (map ran ok) child rest

private theorem walk (cert : only code = true) (installed : j.ledger.code f.codeAt = code)
    (tree : Watched Executed j p o) (path : Reached (start j f) p)
    (other : p.env.owner ≠ client) (prior : Gate.Intact client j.ledger p.journal.ledger) :
    Watched (Snapshot client j.ledger) j p o ∧ Gate.Intact client j.ledger o.pending.ledger := by
  induction tree with
  | next move _ ih =>
    have localStep := Gate.localStep move
    obtain ⟨rest,last⟩ := ih installed (path.next move) (localStep.owner ▸ other)
      (prior.trans (localStep.foreign _ (Ne.symm other)))
    exact ⟨.next move rest,last⟩
  | halt stop =>
    refine ⟨.halt stop,?_⟩
    simp only [close]
    split
    · exact prior
    · exact .refl _ _
  | @enter j p t a b move ran _ child _ _ ih =>
    obtain ⟨ro,frozen⟩ := staticEdge cert installed path move
    obtain ⟨sub,last⟩ := Gate.staticTree child ro frozen frozen
    have enteredCall := entered (Gate.localEnter move).1
    have after : (resume t b).journal.ledger = p.journal.ledger := by
      change (b.finish t.suspended.journal).ledger = _
      unfold Attempt.finish
      split
      · exact last
      · rw [enteredCall.touch]; rfl
    obtain ⟨_,drive⟩ := ran.ran
    have actual := Probe.completed ran.supported drive
    obtain ⟨rest,final⟩ := ih installed (path.returned move actual)
      (enteredCall.owner ▸ other) (after.symm ▸ prior)
    refine ⟨.enter move ran ⟨ro,frozen.symm ▸ prior,last.trans frozen.symm⟩
      (liftTree sub ?_) rest,final⟩
    exact fun _ _ _ _ h => ⟨h.1,h.2.1.symm ▸ prior,h.2.2.trans h.2.1.symm⟩

theorem protect (cert : only code = true) (installed : j.ledger.code f.codeAt = code)
    (other : f.owner ≠ client) (actual : run j f = some o)
    (check : ∀ ⦃s g b⦄, Executed s g b → Snapshot client j.ledger s g b → test s g b) :
    Watched test j (start j f) o ∧ Gate.Intact client j.ledger o.pending.ledger := by
  have tree := (watchRun (protect := Executed) (fun _ h => h) rfl actual).2.1
  obtain ⟨sub,last⟩ := walk cert installed tree .start other (.refl _ _)
  exact ⟨liftTree sub check,last⟩

end FormalEVM.World.Execution.Query

namespace FormalEVM.IR.Auto.Batch.ProjectReplay
open World World.Execution DSL.Fixed Proof ServiceReplay Timed
attribute [local irreducible] World.Execution.run step

variable {σ : Type} {init rt code : Bytes} {plan : Timed.Plan} {ctor : Constructor σ}
    {encode : σ → List Nat} {inv : σ → Prop} {router : Bucket.Plan} {ds : List (Endpoint σ)}
    {groups : List (IR.Auto.Coverage.Group σ)} {ready : σ → EVM.Storage.State → Prop}
    {events : List Event} {peers : Images} {txs : List Transaction} {roots : List Root}
    {token : Address}

def queryImage (images : Images) (txs : List Transaction) (token : Address) (code : Bytes) :=
  Query.only code && (locate images txs).any fun d =>
    decide (token ≠ d.request.addr) && d.peers.code token == code &&
      !World.Calls.precompile token && !World.Calls.precompile d.request.addr

/-- The pool state is taken from the completed journal prefix. Each actual
    query under this peer, including children of a discarded attempt, has
    a Fixed DSL step on that state when it targets the client's own code.
    The supplied policy is also checked on every next direct call, even
    when its gas budget would not suffice to issue a query. -/
def QueriesFromActivation (init rt : Bytes) (plan : Timed.Plan) (ctor : Constructor σ)
    (encode : σ → List Nat) (inv : σ → Prop) (router : Bucket.Plan) (ds : List (Endpoint σ))
    (groups : List (IR.Auto.Coverage.Group σ)) (ready : σ → EVM.Storage.State → Prop)
    (peers : Images) (txs : List Transaction) (roots : List Root) (token : Address) (code : Bytes)
    (policy : State → Frame → Address → σ → Prop) : Prop :=
  ∃ d s fee, locate ((init,rt)::peers) txs = some d ∧
    Creation.run (init ++ d.tx.input) d.request = .created rt s fee ∧
    ∀ op : Opening,
      let entry := Creation.activate d.request.addr rt s d.peers op
      let network := client d init rt s fee :: roots.map (peer entry)
      ∀ xs, ServiceRoots.Admits network (fun _ _ => True) Coverage.Ordinary entry xs →
        ∃ qs k a b, driveJournal entry xs = some (qs,k) ∧
          invoke ctor d.request (decode plan.types.length d.tx.input) = .done a ∧ inv a ∧
          History ds a b ∧ ready b (project k d.request.addr) ∧
          Exact (encode b) (project k d.request.addr) ∧ k.ledger.code token = code ∧
          (∀ i : ServiceReplay.Request, i.frame.owner = token → i.frame.codeAt = token →
            policy (i.credit k) i.frame d.request.addr b) ∧
          ∀ i : ServiceReplay.Request, i.frame.owner = token → i.frame.codeAt = token → i.payable k →
            let j := i.credit k
            Coverage.Ordinary j i.frame →
            ∃ o, World.Execution.run j i.frame = some o ∧ Gate.Intact d.request.addr j.ledger o.pending.ledger ∧
              Watched (fun z g t => Query.Snapshot d.request.addr j.ledger z g t ∧
                (IR.Auto.Coverage.Direct d.request.addr g →
                  ∃ y, IR.Auto.Coverage.StrictStep router ds groups encode z b g t y))
                j (start j i.frame) o

theorem queriesFromActivation {policy : State → Frame → Address → σ → Prop}
    (v : Certified init rt plan ctor encode inv router events ds groups ready)
    (active : NetworkFromActivation init rt plan ctor encode inv router ds groups ready peers txs roots)
    (checked : validated ((init,rt)::peers) txs = true)
    (image : queryImage ((init,rt)::peers) txs token code = true)
    (cert : ∀ j f pool b, World.Calls.precompile f.codeAt = false → j.ledger.code f.codeAt = code →
      World.Calls.precompile pool = false → j.ledger.code pool = rt →
      ready b (project j pool) → policy j f pool b) :
    QueriesFromActivation init rt plan ctor encode inv router ds groups ready peers txs roots token code policy := by
  obtain ⟨d,s,fee,found,created,all⟩ := active
  have known := checkedCode checked found (fun _ => rfl)
  simp only [queryImage,found,Option.any,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.not_eq_true'] at image
  obtain ⟨scan,⟨⟨different,installed⟩,native⟩,poolOK⟩ := image
  refine ⟨d,s,fee,found,created,?_⟩
  intro op entry network xs fit
  obtain ⟨_,rule⟩ := all op
  obtain ⟨qs,k,ran,_,same,_,_,_,result⟩ := rule xs fit
  obtain ⟨_,last,_,record,_,slots⟩ :=
    result _ (.head _)
  obtain ⟨_,_,_,a,invoked,initial,valid,good⟩ := v.constructor.deployed created
  obtain ⟨b,path,pre,exactSlots⟩ := FixedNetwork.audit v record (v.establish good initial.fits valid) initial
  have current : (project k d.request.addr).current = last.current := slots
  have tokenCode : k.ledger.code token = code := by
    rw [same]
    simp only [Creation.activate,Opening.enter,ite_eq_right different]
    exact installed
  refine ⟨qs,k,a,b,ran,invoked,good,path.history .nil,v.closed.openTxn pre current,
    current.trans exactSlots,tokenCode,?_,?_⟩
  · intro i _ atToken
    refine cert _ _ _ _ (atToken ▸ native) ?_ poolOK ?_ ?_
    · rw [atToken,i.images]; exact tokenCode
    · rw [i.images,same]
      simp only [Creation.activate,Opening.enter,↓reduceIte]
    · exact v.closed.openTxn pre ((congrFun (i.slots k) _).trans slots)
  intro i own atToken _ j ordinary
  have sameCode : j.ledger.code = entry.ledger.code := (i.images k).trans same
  have covered : Coverage.Network j i.frame := by
    intro l g node
    refine ⟨?_,ordinary node⟩
    rw [node.images,sameCode]
    by_cases hit : g.codeAt = d.request.addr
    · simp only [entry,Creation.activate,Opening.enter,hit,↓reduceIte]
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).1
    · simp only [entry,Creation.activate,Opening.enter,ite_eq_right hit]; exact known _
  obtain ⟨o,actual⟩ := Coverage.network_total covered
  refine ⟨o,actual,And.symm (Query.protect scan (by rw [atToken,i.images]; exact tokenCode)
    (own ▸ different) actual ?_)⟩
  intro z g t executed snapshot
  refine ⟨snapshot,?_⟩
  intro direct
  obtain ⟨_,drive⟩ := executed.ran
  have present : z.ledger.code d.request.addr = rt := by
    rw [snapshot.2.1.code,sameCode]
    simp only [entry,Creation.activate,Opening.enter,↓reduceIte]
  have state : (project z d.request.addr).current = last.current :=
    snapshot.2.1.persistent.trans ((congrFun (i.slots k) _).trans slots)
  obtain ⟨y,step,_⟩ := v.runtime.strictNext v.supplied v.closed
    ⟨present,v.closed.openTxn pre state⟩ direct (Coverage.Probe.completed executed.supported drive)
  exact ⟨y,step⟩

end FormalEVM.IR.Auto.Batch.ProjectReplay
