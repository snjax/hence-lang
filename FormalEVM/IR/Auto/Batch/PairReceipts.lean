import FormalEVM.IR.Auto.Batch.PairCertificate
import FormalEVM.IR.Auto.Batch.PairState

/-! Convert mixed local replay results to the same gas-sensitive interface
used for ordinary Fixed methods. The caller need only cover the keys of
admitted calls. All other words are checked without a hash assumption. -/
namespace FormalEVM.IR.Auto.Batch.PairReceipts
open EVM World.Execution DSL.Fixed FrameProof Coverage
set_option maxHeartbeats 900000

variable {guarded : Bool} {σ : Type} {slots : σ → List Nat} {pairs : σ → Nat → Nat → Nat}
  {events : List Event} {live : LP.Scope} {c : Bytes} {p : Bucket.Plan}
  {j : State} {f : World.Frame} {d : Endpoint σ} {a : σ}

def key (d : Endpoint σ) (f : World.Frame) :=
  PairWrites.cell d.header f.sender.val (WP.words (World.Pure.input f))

def Readable (live : LP.Scope) (f : World.Frame) :=
  let w := WP.words (World.Pure.input f)
  w 4 < 2^160 ∧ w 36 < 2^160 → live (w 4) (w 36)

def Writable (live : LP.Scope) (d : Endpoint σ) (f : World.Frame) :=
  WidthGuard.accepted d.header (World.Pure.input f) = true → live (key d f).1 (key d f).2

theorem read (link : PairQuery.Linked pairs c p d guarded)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Hit f d) (free : ¬Gate.locked j f.owner) (allow : Region.allowed d.header.size (World.Pure.input f))
    (rep : PairState.Represents live slots pairs a (project j f.owner))
    (bounds : ∀ x y, pairs a x y < modulus) (scope : Readable live f) :
    Metered j f false (Remote.program d a j f) ∧
    ∀ o, World.Execution.run j f = some o → Effect slots j f (Remote.program d a j f) o := by
  have report := (link.2 j f a image native hit trivial).2 free
  rw [ite_eq_left allow] at report
  obtain ⟨cap,rev,data,t,result,bill⟩ := report
  have agrees := result.2 (fun clean => rep.2 _ _ (scope clean)) (bounds _ _)
  exact ⟨Metered.getter ⟨cap,rev,data,t,agrees,bill⟩,
    fun _ actual => Effect.getter actual free rep.1 ⟨cap,rev,data,t,agrees,bill⟩⟩

inductive Change (events : List Event) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame) (o : Outcome) : Prop where
  | abort (failed : o.exit.success = false) (rollback : o.pending = j)
  | commit (valid : WidthGuard.accepted d.header (World.Pure.input f) = true)
      (r : DSL.Fixed.Result σ) (path : Remote.program d a j f = .done r)
      (output : o.exit = .returned (payload r.values))
      (legal : r.logs.all (Eventful.legal events) = true)
      (logs : (project o.pending f.owner).logs =
        (project j f.owner).logs ++ r.logs.map (Eventful.encodeLog f.owner.val))
      (effect : PairWrites.effect slots pairs (key d f) a r.state
        (project j f.owner) (project o.pending f.owner))
      (release : o.pending.ledger.state.transient f.owner 0 = 0)

def BilledWrite (events : List Event) (slots : σ → List Nat) (pairs : σ → Nat → Nat → Nat)
    (d : Endpoint σ) (a : σ) (j : State) (f : World.Frame) :=
  Metered j f true (Remote.program d a j f) ∧
  ∀ o, World.Execution.run j f = some o → Change events slots pairs d a j f o

private theorem failure {cost need : Nat} (failed : Remote.program d a j f = .fail)
    (bill : Charge j f j (.reverted []) cost need) :
    BilledWrite events slots pairs d a j f := by
  constructor
  · rw [failed]; exact .rejected ⟨_,_,bill⟩
  intro o exec
  rcases bill.current exec with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact .abort rfl rfl

private theorem accepted (free : ¬Gate.locked j f.owner)
    (valid : WidthGuard.accepted d.header (World.Pure.input f) = true)
    (cert : Receipt j f (PairWrites.after events slots pairs d a (Surface.message j f)
      (World.Pure.input f) (project j f.owner)) (WidthGuard.acknowledges d.header)) :
    BilledWrite events slots pairs d a j f := by
  obtain ⟨cost,need,rev,t,price,post,bill⟩ := cert
  cases rev
  case true =>
    have failed : t = project j f.owner ∧ Remote.program d a j f = .fail := post
    rw [failed.1,patch_project] at bill
    exact failure failed.2 (cost := cost) (need := need) ⟨price,bill⟩
  change PairWrites.result _ _ _ _ _ _ _ _ _ (Remote.program d a j f) at post
  cases path : Remote.program d a j f <;> rw [path] at post
  all_goals try exact False.elim post
  rename_i r
  obtain ⟨values,legal,logs,change⟩ := post
  have data : successBytes (WidthGuard.acknowledges d.header) = payload r.values := by
    rw [values]; cases WidthGuard.acknowledges d.header <;> rfl
  have charge : Charge j f (patch j f.owner t) (.returned (payload r.values)) cost need := by
    rw [← data]; exact ⟨price,bill⟩
  constructor
  · rw [path]; exact .returned _ _ ⟨_,_,charge⟩
  intro o exec
  rcases charge.current exec with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact .abort rfl rfl
  refine .commit valid r path rfl legal ?_ ?_ (Classical.byContradiction free)
  · exact logs
  exact ⟨change.1,by simpa [project,patch,key,Surface.message] using change.2⟩

private theorem acceptedTyped (free : ¬Gate.locked j f.owner)
    (valid : WidthGuard.accepted d.header (World.Pure.input f) = true)
    (cert : Receipt j f (PairWrites.typedAfter events slots pairs d a (Surface.message j f)
      (World.Pure.input f) (project j f.owner)) (WidthGuard.acknowledges d.header)
      (PairWrites.why d a (Surface.message j f) (World.Pure.input f))) :
    BilledWrite events slots pairs d a j f := by
  obtain ⟨cost,need,rev,t,price,post,bill⟩ := cert
  cases rev
  case false => exact accepted free valid ⟨cost,need,false,t,price,post,bill⟩
  change t = project j f.owner ∧ PairWrites.rejection (Remote.program d a j f) at post
  rw [post.1,patch_project] at bill
  change ∀ gas, World.Execution.run j {f with gas} = FrameProof.result j j true cost need gas
    (WidthGuard.acknowledges d.header) (PairWrites.explanation (Remote.program d a j f)) at bill
  cases path : Remote.program d a j f <;> rw [path] at post bill
  all_goals try exact False.elim post.2
  case fail => exact failure path (cost := cost) (need := need) ⟨price,bill⟩
  case reason msg =>
    have charge : Charge j f j (.reverted msg.encode) cost need := ⟨price,bill⟩
    constructor
    · rw [path]; exact .explained msg ⟨_,_,charge⟩
    intro o exec
    rcases charge.current exec with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact .abort rfl rfl

theorem write (link : PairWrites.Linked events slots pairs c p d guarded)
    (image : j.ledger.code f.codeAt = c) (native : World.Calls.precompile f.codeAt = false)
    (hit : Hit f d) (free : ¬Gate.locked j f.owner) (allow : Region.allowed d.header.size (World.Pure.input f))
    (rep : PairState.Represents live slots pairs a (project j f.owner))
    (words : Words slots a) (bounds : ∀ x y, pairs a x y < modulus)
    (scope : Writable live d f) : BilledWrite events slots pairs d a j f := by
  obtain ⟨typed,_,ts,_,linked⟩ := link
  have pre : PairWrites.premise slots pairs d f a (project j f.owner) := by
    refine ⟨⟨rep.1,words⟩,fun valid spends => ⟨rep.2 _ _ ?_,bounds _ _⟩⟩
    simpa only [key,PairWrites.cell,ite_eq_left spends] using scope valid
  have cert := (linked j f a image native hit pre).2 free
  rw [ite_eq_left allow] at cert
  split at cert
  next valid =>
    split at cert
    next ro =>
      refine ⟨.staticViolation rfl ro cert,fun o actual => ?_⟩
      cases Option.some.inj (actual.symm.trans cert)
      exact .abort rfl rfl
    cases typed
    · exact accepted free valid cert
    exact acceptedTyped free valid cert
  next invalid =>
    have failed : Remote.program d a j f = .fail := ite_eq_right invalid
    let cost := FixedEntry.fee p f d.header guarded + WidthGuard.charge (World.Pure.input f) ts + 5
    apply failure failed (cost := cost) (need := cost)
    refine ⟨Nat.le_refl _,fun gas => ?_⟩
    have q := (linked j {f with gas} a image native hit pre).2 free
    rw [show World.Pure.input {f with gas} = World.Pure.input f from rfl,
        ite_eq_left allow,ite_eq_right invalid] at q
    exact q.trans (by
      change (if gas < cost then some (⟨j,.exception,0,[]⟩ : Outcome)
        else some ⟨j,.reverted [],gas-cost,[]⟩) = _
      split <;> rfl)

end FormalEVM.IR.Auto.Batch.PairReceipts
