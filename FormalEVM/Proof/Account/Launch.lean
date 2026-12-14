import FormalEVM.Proof.Account.History

namespace FormalEVM.Proof.Account
open World World.Execution EVM.Deployment

/-- Activation projects the created account into a fresh transaction.
    Sender nonce, ETH settlement and address derivation belong to the
    creation envelope, as in EVM.Deployment.run. -/
def publish (l : Calls.Ledger Accounts) (target : Address) (image : Bytes)
    (post : EVM.Storage.State) : State :=
  let current := fun a => if a = target then post.current else l.state.current a
  {ledger := {l with
    code := fun a => if a = target then image else l.code a
    nonce := fun a => if a = target then 1 else l.nonce a
    state := {current, original := current}}}

abbrev vacant (l : Calls.Ledger Accounts) (target : Address) :=
  l.nonce target = 0 ∧ l.code target = []

def launch (init : Bytes) (l : Calls.Ledger Accounts) (creator target : Address)
    (gas : Nat) (access : AccessList) : Option State :=
  if vacant l target then
    match EVM.Deployment.run init creator.val target.val 0 gas access with
    | .created image post _ => some (publish l target image post)
    | _ => none
  else none

variable {c : DSL.Contract} {init rt : Bytes} {prices : Prices}
    {intrinsic paid fee gas : Nat} {slot v u : String} {e : DSL.Expr} {g : Bool}
    {target : Address} {l : Calls.Ledger Accounts} {access : AccessList}

/-- Recover the names of the compiled ABI and field from the source
    contract. Neither field placement nor selector IDs are supplied by
    clients of the package. -/
theorem Package.proofs (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Account.Shape c slot v u e g) :
    EVM.methodID (v ++ "(address)") ≠ EVM.methodID (u ++ "(uint256)") ∧
      Refines c slot rt (22113+prices.updateCost+fee) := by
  obtain ⟨s,r,w,_,_,other,diff,refines,_⟩ := cert.model
  have fields : [s] = [slot] := (congrArg DSL.Contract.fields other.2.2.2).symm.trans
    (congrArg DSL.Contract.fields shape.2.2.2)
  have names : [r,w] = [v,u] :=
    congrArg (List.map (fun m : DSL.Method => m.name)) (other.methods.symm.trans shape.methods)
  simp only [List.cons.injEq,and_true] at fields names
  obtain ⟨rfl,rfl⟩ := names
  subst s
  exact ⟨diff,refines⟩

/-- Includes exact creation price, DSL initialization, bytecode activation,
    arbitrary raw requests and per-address reconstruction of storage.
    The initial access list is charged to deployment. Later transaction
    openings have their own warm sets. -/
theorem Package.history (cert : Package prices c init rt intrinsic paid fee)
    (shape : DSL.Account.Shape c slot v u e g)
    (native : Calls.precompile target = false) (free : vacant l target)
    (budget : max intrinsic paid + accessFee access ≤ gas) (creator : Address) :
    EVM.Deployment.run init creator.val target.val 0 gas access =
      .created rt (initial target.val access) (paid + accessFee access) ∧
    c.initializes creator.val [] {result := .success 0} DSL.empty ∧
    ∃ j, launch init l creator target gas access = some j ∧
      (∀ k, j.ledger.state.current target k = 0) ∧
      ∀ calls, (∀ i ∈ calls, Direct target i.frame) →
        ∃ receipts final last, Audit c (22113+prices.updateCost+fee) target rt slot u e
          calls j DSL.empty receipts final last := by
  have created : EVM.Deployment.run init creator.val target.val 0 gas access =
      .created rt (initial target.val access) (paid + accessFee access) := by
    rw [cert.deployment.receipt,ite_eq_left rfl,install,ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have zero (k : Nat) :
      (publish l target rt (initial target.val access)).ledger.state.current target k = 0 := by
    simp [publish,initial]
  have link : Linked target rt slot (publish l target rt (initial target.val access)) DSL.empty := by
    refine ⟨native,by simp [publish],?_⟩
    intro k _
    exact ⟨zero k,Nat.lt_of_le_of_lt (Nat.le_of_eq (zero k)) (show 0 < EVM.modulus by decide)⟩
  obtain ⟨diff,model⟩ := cert.proofs shape
  refine ⟨created,(cert.deployment.initSpec creator.val (decide_eq_true creator.isLt) _ _).mpr
    ⟨rfl,rfl⟩,_,?_,zero,fun _ ok => link.audit cert.closedABI model shape diff ok⟩
  rw [launch,ite_eq_left free,created]

end FormalEVM.Proof.Account
