import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.DSL.ThreePool.Math

namespace FormalEVM.DSL.ThreePool
open Fixed Math
open scoped Fixed

def triple (v : Vector Nat 3) : Triple := ⟨v[0], v[1], v[2]⟩
def words (v : Triple) := [v.x,v.y,v.z]
def zeros : Triple := ⟨0,0,0⟩

structure Pool where
  owner : Nat
  coins : Triple
  token : Nat
  balances : Triple := zeros
  fee : Nat
  adminFee : Nat
  initialA : Nat
  futureA : Nat
  initialTime : Nat := 0
  futureTime : Nat := 0
  feeDeadline : Nat := 0
  ownerDeadline : Nat := 0
  futureFee : Nat := 0
  futureAdminFee : Nat := 0
  futureOwner : Nat := 0
  killed : Bool := false
  killDeadline : Nat
  deriving Repr, DecidableEq

def Pool.amp (s : Pool) (time : Nat) := ramp s.initialA s.futureA s.initialTime s.futureTime time

def init : Constructor Pool :=
  creation (msg) (owner: address, coins: address[3], lp: address, amp: uint256,
      fee: uint256, admin: uint256) => do
    let assets := triple coins
    require (assets.x ≠ 0 ∧ assets.y ≠ 0 ∧ assets.z ≠ 0)
    let deadline ← add msg.time (60 * 86400)
    return {owner, coins := assets, token := lp, initialA := amp, futureA := amp,
            fee, adminFee := admin, killDeadline := deadline}

namespace Events
private def account : Field × Bool := (.scalar .address,true)
private def deadline : Field × Bool := (.scalar .uint,true)
private def u : Field × Bool := (.scalar .uint,false)
private def i : Field × Bool := (.scalar .int128,false)
private def amounts : Field × Bool := (.vector .uint 3,false)

def swap : Event := ⟨"TokenExchange",[account,i,u,i,u]⟩
def deposit : Event := ⟨"AddLiquidity",[account,amounts,amounts,u,u]⟩
def withdraw : Event := ⟨"RemoveLiquidity",[account,amounts,amounts,u]⟩
def withdrawOne : Event := ⟨"RemoveLiquidityOne",[account,u,u]⟩
def imbalance : Event := ⟨"RemoveLiquidityImbalance",[account,amounts,amounts,u,u]⟩
def queueOwner : Event := ⟨"CommitNewAdmin",[deadline,account]⟩
def owner : Event := ⟨"NewAdmin",[account]⟩
def queueFee : Event := ⟨"CommitNewFee",[deadline,u,u]⟩
def fee : Event := ⟨"NewFee",[u,u]⟩
def ramp : Event := ⟨"RampA",[u,u,u,u]⟩
def stop : Event := ⟨"StopRampA",[u,u]⟩

def all := [swap,deposit,withdraw,withdrawOne,imbalance,queueOwner,owner,queueFee,fee,ramp,stop]
end Events

abbrev Transition := Flow (Result Pool)
def commit (s : Pool) : Transition := pure {state := s}
def emit (s : Pool) (event : Event) (data : List Nat) : Transition :=
  pure {state := s, logs := [⟨event,data⟩]}

end FormalEVM.DSL.ThreePool
