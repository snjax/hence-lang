import Hence.Core.Sound.Machine
import Hence.Core.Storage.Gas
import Hence.EVM.Deployment

/-! A creation transaction in an arbitrary world.

The initcode runs as the image of the new account, with empty calldata and
after the ether has arrived. Other accounts are whatever they are. The image
stays visible as code of the new account while the constructor runs, whereas a
real EXTCODESIZE of that address is zero, and a real call to it finds no code.
No certified constructor can tell: the symbolic executor accepts EXTCODESIZE only
for the target of an earlier call, and `Exec.alone` refuses a constructor with
calls. Whoever admits calls in constructors has to change this model first. -/
namespace Hence.Core
open EVM (Bytes Hash modulus)
open World hiding Bytes
open World.Execution Storage Sound

/-- What the deployer chooses, and the world it acts in. -/
structure Order where
  world : State
  sender : Address
  me : Address
  value : Nat := 0
  /-- The gas limit of the transaction. -/
  gas : Nat
  /-- Only its price matters here. The warm accounts are those of `world`. -/
  access : EVM.Deployment.AccessList := []
  /-- What follows the creation code: the encoded arguments, or any other bytes. -/
  data : Bytes := []

namespace Order
variable (o : Order) (c : Bytes)

def intrinsic : Nat := EVM.Deployment.base c + EVM.Deployment.accessFee o.access

/-- The world the constructor sees. -/
def entry : State :=
  let l := o.world.ledger.transfer o.sender o.me o.value
  {o.world with ledger := {l with
    code := fun a => if a = o.me then c else l.code a
    nonce := fun a => if a = o.me then 1 else l.nonce a}}

def frame : Frame := ⟨o.me,o.me,o.sender,o.value,[],o.gas - o.intrinsic c,false⟩

/-- The address is unused, the sender can pay, and less than `2^256` wei
    exist. Nothing else is assumed about the world. Ether may already be at
    the address. -/
structure Lawful : Prop where
  code : o.world.ledger.code o.me = []
  nonce : o.world.ledger.nonce o.me = 0
  storage : o.world.ledger.state.current o.me = fun _ => 0
  transient : o.world.ledger.state.transient o.me = fun _ => 0
  native : World.Calls.precompile o.me = false
  funds : o.value ≤ o.world.ledger.balance o.sender
  ether : supply o.world.ledger.balance < modulus
  gas : o.gas < modulus

end Order

inductive Birth where
  | invalid
  /-- Out of gas or an invalid instruction. Nothing is left. -/
  | exhausted
  | failed (data : Bytes)
  /-- The world with the new contract. -/
  | created (post : State)

/-- The world after the code was deposited. -/
def deposited (me : Address) (code : Bytes) (j : State) : State :=
  {j with ledger := {j.ledger with code := fun a => if a = me then code else j.ledger.code a}}

def Birth.settle (me : Address) : Option Outcome → Option Birth
  | some ⟨j,.returned code,left,_⟩ =>
    if EVM.Deployment.validCode code ∧ EVM.Deployment.deposit code ≤ left then
      some (.created (deposited me code j))
    else some .exhausted
  | some ⟨_,.reverted data,_,_⟩ => some (.failed data)
  | some _ => some .exhausted
  | none => none

def birth [H : Hash] (o : Order) (c : Bytes) : Option Birth :=
  if 49152 < c.length ∨ o.gas < o.intrinsic c then some .invalid
  else Birth.settle o.me (eval (o.entry c) (start (o.entry c) (o.frame c)))

/-- The gas that is left after the initcode `c`, and after the deposit of the code if it returned one. -/
def Order.left [H : Hash] (o : Order) (c : Bytes) : Nat :=
  match eval (o.entry c) (start (o.entry c) (o.frame c)) with
  | some ⟨_,.returned code,left,_⟩ => left - EVM.Deployment.deposit code
  | some ⟨_,_,left,_⟩ => left
  | none => 0

def birthGame (o : Order) (c : Bytes) : Game (Option Birth) :=
  if 49152 < c.length ∨ o.gas < o.intrinsic c then .done (some .invalid)
  else (follow (o.entry c) ((o.frame c).gas+1) (start (o.entry c) (o.frame c))).bind fun out =>
    .done (Birth.settle o.me out)

theorem birthGame_eval (H : Hash) (o : Order) (c : Bytes) :
    (birthGame o c).eval H = birth (H := H) o c := by
  unfold birthGame birth
  split
  · rfl
  · rw [Game.eval_bind,follow_eval]; rfl

/-- The intrinsic price covers the one hash a frame may leave unpaid. -/
theorem birthGame_count [H : Hash] (o : Order) (c : Bytes) :
    30 * ((birthGame o c).asked H).length ≤ o.gas := by
  unfold birthGame
  split
  · exact Nat.zero_le _
  next ok =>
    have := follow_count (H := H) ((o.frame c).gas+1) (o.entry c) (start (o.entry c) (o.frame c))
    have gas : (start (o.entry c) (o.frame c)).env.gas = o.gas - o.intrinsic c := rfl
    have base : 30 ≤ o.intrinsic c := by unfold Order.intrinsic EVM.Deployment.base; omega
    rw [Game.asked_bind,Game.asked,List.append_nil]
    omega

end Hence.Core
