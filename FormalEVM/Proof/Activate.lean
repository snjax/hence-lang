import FormalEVM.Proof.Deployment
import FormalEVM.World.Execution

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

theorem pricedLaunch {c : DSL.Contract} {init rt : Bytes} {intrinsic paid gas : Nat}
    {l : Calls.Ledger Accounts} {target : Address} {access : AccessList}
    (creator : Address) (price : Proof.Deployment.Price c init rt intrinsic paid)
    (free : vacant l target) (budget : max intrinsic paid + accessFee access ≤ gas) :
    launch init l creator target gas access =
      some (publish l target rt (initial target.val access)) := by
  rw [launch,ite_eq_left free,price.receipt,ite_eq_left rfl,install,ite_eq_right (by omega),
    ite_eq_right (by omega)]

end FormalEVM.Proof.Account
