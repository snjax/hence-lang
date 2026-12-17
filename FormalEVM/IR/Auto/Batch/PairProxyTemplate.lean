import FormalEVM.IR.Auto.Batch.PairProxyTotal

/-! Check a proxy constructor and two implementation certificates before
    choosing the deployer, constructor data, wrapper address or any calldata. -/
namespace FormalEVM.IR.Auto.Batch.PairProxy
open EVM DSL.Fixed Coverage PairHistory Proof.Account.Proxy ProxyJournal

variable {α β : Type}

def Roles (d : Config) : Prop :=
  10 < d.admin.val ∧ 10 < d.first.val ∧ 10 < d.second.val ∧
  d.admin ≠ d.first ∧ d.admin ≠ d.second ∧ d.first ≠ d.second

instance (d : Config) : Decidable (Roles d) := by unfold Roles; infer_instance

/-- Bind the exact wrapper bytes to the selected roles and the original
    constructor plan. Both ABIs must leave the admin selector free. -/
def checkTemplate (d : Config) (wrapper : Bytes) (plan : Timed.Plan)
    (ds : List (Endpoint α)) (ds' : List (Endpoint β)) : Bool :=
  Timed.checked wrapper d.runtime plan && decide (wrapper.length + 32 * plan.types.length ≤ 49152) &&
    decide (Roles d) && clearABI ds && clearABI ds'

/-- Include the verified constructor independently of a successful deployment.
    Universal requires that both implementation images are installed, and the
    wrapper has a distinct non-precompile address. -/
def Template (d : Config) (wrapper : Bytes) (plan : Timed.Plan) (ctor : Constructor α)
    (left : Model α) (right : Model β) (extend : α → β) : Prop :=
  Roles d ∧ Timed.Verified wrapper d.runtime plan ctor left.slots
    (fun a => left.safe a ∧ left.pairs a = fun _ _ => 0) ∧
  Universal d wrapper plan ctor left right extend

theorem template {d : Config} {wrapper boot code : Bytes} {plan : Timed.Plan} {ctor : Constructor α}
    {slots : α → List Nat} {pairs : α → Nat → Nat → Nat} {safe : α → Prop}
    {router : Bucket.Plan} {events : List Event} {ds : List (Endpoint α)}
    {gs : List (Group α)} {r w : List Nat} {guarded : Bool}
    {previous current : List String} {extend : α → β} {right : Model β}
    (earlier : PairCertificate boot code plan ctor slots pairs safe router events ds gs r w guarded)
    (later : right.Verified)
    (migration : Migration previous current slots right.slots pairs right.pairs safe right.safe extend)
    (localE : localRows gs = true) (localL : localRows right.gs = true)
    (small : Replies ds) (small' : Replies right.ds)
    (ok : checkTemplate d wrapper plan ds right.ds = true) :
    Template d wrapper plan ctor (Model.ofCertificate earlier) right extend := by
  simp only [checkTemplate, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨checkedBytes,size⟩,valid⟩,clear⟩,clear'⟩ := ok
  have installed : Timed.Verified wrapper d.runtime plan ctor slots
      (fun a => safe a ∧ pairs a = fun _ _ => 0) :=
    ⟨checkedBytes,size,earlier.installed.abi,earlier.installed.link⟩
  -- This seed contains only static facts. Checked.universal recomputes the
  -- scope for every sequence and requires separation on that actual footprint.
  have base : Checked (Model.ofCertificate earlier) right extend [] :=
    ⟨Model.verified earlier,later,⟨Bool.and_eq_true_iff.mpr ⟨localE,clear⟩,
      Bool.and_eq_true_iff.mpr ⟨localL,clear'⟩⟩,
      PairScope.separate rfl,protects.sound rfl,previous,current,migration⟩
  exact ⟨valid,installed,base.universal installed ⟨small,small'⟩⟩

end FormalEVM.IR.Auto.Batch.PairProxy
