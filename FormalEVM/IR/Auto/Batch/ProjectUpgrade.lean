import FormalEVM.IR.Auto.Batch.ProjectReceipts
import FormalEVM.IR.Auto.Batch.PairMigration

/-! Connect an arbitrary admitted prefix of a linked project to a migration
    at its actual final ledger. Extra allowance keys need agreement from
    deployment, even when the client first reads them after the switch.
    Reuse the checked projection and its EVM receipts on the enlarged scope. -/
namespace FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
open World World.Execution Proof ServiceReplay Timed DSL.Fixed
attribute [local irreducible] World.Execution.run Creation.run step driveJournal

variable {init rt : Bytes} {peers : Images} {roles : List (Nat × Address)}
    {txs : List Transaction} {a b : Audit} {σ τ : Type}
    {p0 : Timed.Plan} {ctor : Constructor σ} {slots : σ → List Nat}
    {pairs : σ → Nat → Nat → Nat} {safe : σ → Prop} {p : Bucket.Plan}
    {events : List Event} {ds : List (Endpoint σ)} {gs : List (IR.Auto.Coverage.Group σ)}
    {r w : List Nat} {migrate : σ → τ} {previous current : List String}
    {slots' : τ → List Nat} {pairs' : τ → Nat → Nat → Nat} {safe' : τ → Prop}
    {item : Bundle.Item} {qs : List RecordedCall} {extra : List PairScope.Key}

theorem Certified.map (prior : Certified init rt peers roles txs a)
    (post : ∀ {j item net xs qs k}, a j item net xs qs k → b j item net xs qs k) :
    Certified init rt peers roles txs b := by
  obtain ⟨d,s,fee,found,made,ready,any⟩ := prior
  refine ⟨d,s,fee,found,made,ready,?_⟩
  intro xs admit
  obtain ⟨qs,k,ran,order,images,seen,all,audit⟩ := any xs admit
  exact ⟨qs,k,ran,order,images,seen,all,post audit⟩

theorem Certified.left (prior : Certified init rt peers roles txs (combine a b)) :
    Certified init rt peers roles txs a := prior.map (fun h => h.1)

def prefixKeys (ds : List (Endpoint σ)) (r w : List Nat) (item : Bundle.Item)
    (qs : List RecordedCall) :=
  PairNetwork.keys ds r w (ServiceRoots.Checks.footprint item.target qs)

/-- Check the union, since checking the two lists independently would
    miss collisions between a historical and a future allowance key. -/
def upgradeKeys (ds : List (Endpoint σ)) (r w : List Nat) (extra : List PairScope.Key) : Test :=
  fun item qs => clientKeys ds r w item qs &&
    PairScope.check (fun key => LP.limit key.1 key.2) (prefixKeys ds r w item qs ++ extra)

private theorem widen {owner : Address} {before after : EVM.Storage.State} {calls}
    {keys : List PairScope.Key}
    (past : Recorded rt owner (fun j f => PairNetwork.gate true j f ∧
      PairHistory.Covers ds r w (PairScope.scope keys) f) before calls after) :
    Recorded rt owner (fun j f => PairNetwork.gate true j f ∧
      PairHistory.Covers ds r w (PairScope.scope (keys ++ extra)) f) before calls after := by
  induction past with
  | nil => exact .nil
  | cons own installed allowed same ran _ ih =>
    refine .cons own installed ⟨allowed.1,?_⟩ same ran ih
    intro d member hit ok
    have h := allowed.2 d member hit ok
    exact ⟨fun read valid => List.mem_append_left _ (h.1 read valid),
      fun write valid => List.mem_append_left _ (h.2 write valid)⟩

/-- The deployment request is an explicit argument to preserve the actual
    constructor input, e.g. its choice of provider addresses. The linked
    postcondition is for an image replacement only. Execution of the new
    code still requires that image's own certificate. -/
def migrationAt (init : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (migrate : σ → τ) (slots' : τ → List Nat)
    (pairs' : τ → Nat → Nat → Nat) (safe' : τ → Prop) (extra : List PairScope.Key) : Audit :=
  fun _ item _ _ qs k =>
    let live := PairScope.scope (prefixKeys ds r w item qs ++ extra)
    let state := project k item.target
    LP.Separate live ∧
    ∀ (req : Creation.Request) (data : Bytes), req.addr = item.target → item.init = init ++ data →
      Creation.run item.init req = .created item.image item.post item.paid →
      ∃ calls a b, ServiceRoots.Projection.Extracts item.target qs calls ∧
        invoke ctor req (decode p0.types.length data) = .done a ∧
        PairNetwork.Path (PairHistory.Ready live slots pairs safe)
          (fun q x y => PairHistory.ReceiptAt true p events slots pairs ds
            (PairHistory.groups gs r w) q.entry x q.frame q.receipt y) a calls b ∧
        History ds a b ∧ PairHistory.Ready live slots pairs safe b state ∧
        slots' (migrate b) = slots b ∧ pairs' (migrate b) = pairs b ∧
        PairHistory.Ready live slots' pairs' safe' (migrate b) state ∧
        ∀ (code : Bytes) (op : Opening),
          let resumed := PairHistory.replaceImage item.target code k op
          let images := fun x => if x = item.target then code else k.ledger.code x
          resumed.ledger.state.current = k.ledger.state.current ∧
          resumed.ledger.nonce = k.ledger.nonce ∧
          PairHistory.Linked item.target images code (PairHistory.Ready live slots' pairs' safe')
            resumed (migrate b)

def upgrade (init rt : Bytes) (p0 : Timed.Plan) (ctor : Constructor σ) (slots : σ → List Nat)
    (pairs : σ → Nat → Nat → Nat) (safe : σ → Prop) (p : Bucket.Plan)
    (events : List Event) (ds : List (Endpoint σ)) (gs : List (IR.Auto.Coverage.Group σ))
    (r w : List Nat) (migrate : σ → τ) (slots' : τ → List Nat)
    (pairs' : τ → Nat → Nat → Nat) (safe' : τ → Prop) : Audit :=
  combine (main init rt p0 ctor slots pairs safe p events ds gs r w)
    (fun j item net xs qs k => ∀ extra, upgradeKeys ds r w extra item qs = true →
      migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
        extra j item net xs qs k)

theorem migrateProjected {j k : State} {net xs}
    (prior : clientResult init rt p0 ctor slots pairs safe p events ds gs r w j item net xs qs k)
    (cert : PairCertificate init rt p0 ctor slots pairs safe p events ds gs r w)
    (m : PairHistory.Migration previous current slots slots' pairs pairs' safe safe' migrate)
    (sep : LP.Separate (PairScope.scope (prefixKeys ds r w item qs ++ extra))) :
    migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe'
      extra j item net xs qs k := by
  obtain ⟨calls,last,extracted,record,_,final⟩ := prior.2.2.2 item (.head _)
  refine ⟨sep,?_⟩
  intro req data _ eq made
  rw [eq] at made
  obtain ⟨_,_,_,a,source,exactSlots,valid,good,zero⟩ := cert.installed.deployed made
  let live := PairScope.scope (prefixKeys ds r w item qs ++ extra)
  have ready : PairHistory.Ready live slots pairs safe a item.post :=
    ⟨PairState.Represents.initial exactSlots zero (cert.disjoint a),valid,good,
      by rw [zero]; exact fun _ _ => (by decide : 0 < EVM.modulus)⟩
  rw [prior.1] at record
  obtain ⟨b,path,post,past⟩ := PairNetwork.audit cert (by intro h; contradiction) sep
    (widen (keys := prefixKeys ds r w item qs) record) ready .nil
  have actual := post.same (t := project k item.target) final
  have migrated := m.switch actual
  refine ⟨calls,a,b,extracted,source,path,past,actual,m.slots b,m.pairs b,migrated,?_⟩
  intro code op
  exact ⟨rfl,rfl,⟨⟨by simp [PairHistory.replaceImage,Opening.enter],migrated.same rfl⟩,rfl,rfl⟩⟩

theorem Certified.upgrade
    (prior : Certified init rt peers roles txs (main init rt p0 ctor slots pairs safe p events ds gs r w))
    (cert : PairCertificate init rt p0 ctor slots pairs safe p events ds gs r w)
    (m : PairHistory.Migration previous current slots slots' pairs pairs' safe safe' migrate) :
    Certified init rt peers roles txs
      (ProjectNetwork.upgrade init rt p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe') := by
  apply prior.map
  intro j item net xs qs k proof
  refine ⟨proof,?_⟩
  intro extra check
  obtain ⟨original,union⟩ := Bool.and_eq_true_iff.mp check
  exact migrateProjected (resolveClient original proof) cert m (PairScope.separate union)

/-- Use the same postcondition with ProjectNetwork.recorded on a concrete history. -/
theorem resolveUpgrade : Resolves (upgradeKeys ds r w extra)
    (upgrade init rt p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe')
    (migrationAt init p0 ctor slots pairs safe p events ds gs r w migrate slots' pairs' safe' extra) :=
  fun h proof => proof.2 extra h

end FormalEVM.IR.Auto.Batch.ProjectReplay.ProjectNetwork
