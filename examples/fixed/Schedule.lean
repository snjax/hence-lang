import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Ramp
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Schedule (s, msg) {
  state owner : address
  state initial, target, started, deadline : Nat
  invariant s.started ≤ s.deadline

  event Scheduled(uint256, uint256, uint256, uint256)
  event Frozen(uint256, uint256)

  let price := ramp s.initial s.target s.started s.deadline msg.time

  constructor(rate : uint256) => pure { owner := msg.sender, initial := rate, target := rate }

  view current() : uint256 => do
    return ← price

  external schedule(rate : uint256, untilTime : uint256) => do
    require (msg.sender = s.owner)
    let soonest ← checked (msg.time + 3600)
    require (soonest ≤ untilTime)
    let x ← price
    require (0 < rate ∧ rate < 10000)
    update s { initial = x, target = rate, started = msg.time, deadline = untilTime }
      emit Scheduled(x, rate, msg.time, untilTime)

  external freeze() => do
    require (msg.sender = s.owner)
    let x ← price
    update s { initial = x, target = x, started = msg.time, deadline = msg.time }
      emit Frozen(x, msg.time)
}
