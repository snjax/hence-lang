import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- StableSwap swap profile with 18/6/6 decimals. One initial provider.
   Reserves use normalized units, admin balances use native token units.
   D and Y are internal mathematical choices, never caller arguments. -/
set_option maxHeartbeats 5000000 in
contract Stable {
  guard transient
  const scale = 10^12

  entity Coin(owner: address) using TokenABI certified Token {
    reserve: Nat
    accrued: Nat
  }
  links distinct { pool: address coinA: Coin coinB: Coin coinC: Coin }
  state provider: address
  state shares: Nat

  invariant 5999*shares*(27*coinA.reserve*coinB.reserve*coinC.reserve)
          + shares*shares*shares*shares
         <= 6000*(coinA.reserve+coinB.reserve+coinC.reserve)
          * (27*coinA.reserve*coinB.reserve*coinC.reserve)

  event Seed(indexed address, Nat)
  event Exchange(indexed address, indexed address, indexed address, Nat, Nat, Nat)

  external view reserves(token: Coin) = token.reserve
  external view adminFees(token: Coin) = token.accrued
  external view totalShares() = shares

  transition collect(asset: Coin, amount: Nat) {
    require call asset.transferFrom(msg.sender, pool, amount)
  }

  external seed(lots: Nat) {
    require shares == 0
    require lots > 0
    require msg.sender != pool
    let quantity = scale*lots
    collect(coinA, quantity)
    collect(coinB, lots)
    collect(coinC, lots)
    coinA.reserve = quantity
    coinB.reserve = quantity
    coinC.reserve = quantity
    provider = msg.sender
    shares = 3*quantity
    emit Seed(msg.sender, 3*quantity)
  }

  transition gross(x: Nat, y: Nat, z: Nat, dx: Nat) {
    require x > 0
    require y > 0
    require z > 0
    let w = 27*x*y*z
    let d = boundary t <= 2*(x+y+z) {
      6000*(x+y+z)*w <= 5999*t*w + t*t*t*t
    }
    let u = x+dx
    let v = boundary t <= d*d*d*d {
      5999*d*(27*u*t*z) + d*d*d*d <= 6000*(u+t+z)*(27*u*t*z)
    }
    require v < y
    return y-v
  }

  transition exchange(input: Coin, output: Coin, third: Coin, unitIn: Nat, unitOut: Nat,
      amount: Nat, minimum: Nat) {
    require amount > 0
    require minimum > 0
    require msg.sender != pool
    let dx = amount*unitIn
    let dy = gross(input.reserve, output.reserve, third.reserve, dx)
    let fee = dy / 2500
    let admin = fee / 2 / unitOut
    let paid = (dy-fee) / unitOut
    require paid >= minimum
    collect(input, amount)
    require call output.transfer(msg.sender, paid)
    input.reserve += dx
    output.reserve -= (paid+admin)*unitOut
    output.accrued += admin
    emit Exchange(msg.sender, input, output, amount, paid, admin)
    return paid
  }

  external swapAB(amount: Nat, minimum: Nat) {
    let payout = exchange(coinA, coinB, coinC, 1, scale, amount, minimum)
    return payout
  }
  external swapAC(amount: Nat, minimum: Nat) {
    let payout = exchange(coinA, coinC, coinB, 1, scale, amount, minimum)
    return payout
  }
  external swapBA(amount: Nat, minimum: Nat) {
    let payout = exchange(coinB, coinA, coinC, scale, 1, amount, minimum)
    return payout
  }
  external swapBC(amount: Nat, minimum: Nat) {
    let payout = exchange(coinB, coinC, coinA, scale, scale, amount, minimum)
    return payout
  }
  external swapCA(amount: Nat, minimum: Nat) {
    let payout = exchange(coinC, coinA, coinB, scale, 1, amount, minimum)
    return payout
  }
  external swapCB(amount: Nat, minimum: Nat) {
    let payout = exchange(coinC, coinB, coinA, scale, scale, amount, minimum)
    return payout
  }
}

set_option maxHeartbeats 5000000 in
link Stable nonzero outsideCancunPrecompiles { pool := 257, coinA := 30, coinB := 40, coinC := 50 }

end FormalEVM.DSL.Examples
