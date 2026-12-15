import FormalEVM.DSL.Fixed.Syntax
import FormalEVM.IR.Auto.Batch.Replay

namespace FormalEVM.ConstructorTest
open EVM IR.Auto IR.Auto.Batch IR.Auto.Batch.Timed DSL.Fixed
open scoped DSL.Fixed
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
structure Wallet where
  asset : Nat
  untilTime : Nat
  budget : Nat
def source : Constructor Wallet :=
  creation (msg) (asset : address, budget : uint256) => do
    require (asset ≠ 0)
    let untilTime ← DSL.Checked.add msg.time (60 * 60)
    return {asset,untilTime,budget}
def plan : Plan := {
  types := [.address,.uint], nonzero := [0], delay := 3600, slot := 1
  writes := [⟨0,.arg 0⟩, ⟨2,.arg 1⟩]
}
def slots (w : Wallet) := [w.asset, w.untilTime, w.budget]
def Legal (w : Wallet) := w.asset < 2^160
theorem test : Meaning plan source slots Legal := by
  replay_constructor plan, source, slots with [Legal]

def otherSlots (w : Wallet) := [w.asset, w.budget, w.untilTime]
def hidden (w : Wallet) := [w.asset, w.untilTime, w.budget, 1]
def narrow (w : Wallet) := w.asset < 2^159
def shifted : Plan := {plan with delay := 3601}
def unchecked : Constructor Wallet :=
  creation (msg) (asset : address, budget : uint256) => do
    require (asset ≠ 0)
    return {asset,untilTime := msg.time + 3600,budget}
def extra : Constructor Wallet :=
  creation (msg) (asset : address, budget : uint256) => do
    require (asset ≠ 0 ∧ budget ≠ 0)
    let untilTime ← DSL.Checked.add msg.time (60 * 60)
    return {asset,untilTime,budget}

-- Meaning has no sampled arguments. Each mutation must stop the replay.
example : True := by
  fail_if_success
    have bad : Meaning plan source otherSlots Legal := by
      replay_constructor plan, source, otherSlots with [Legal]
  fail_if_success
    have bad : Meaning plan source hidden Legal := by
      replay_constructor plan, source, hidden with [Legal]
  fail_if_success
    have bad : Meaning plan source slots narrow := by
      replay_constructor plan, source, slots with [narrow]
  fail_if_success
    have bad : Meaning shifted source slots Legal := by
      replay_constructor shifted, source, slots with [Legal]
  fail_if_success
    have bad : Meaning plan unchecked slots Legal := by
      replay_constructor plan, unchecked, slots with [Legal]
  fail_if_success
    have bad : Meaning plan extra slots Legal := by
      replay_constructor plan, extra, slots with [Legal]
  trivial

end FormalEVM.ConstructorTest
