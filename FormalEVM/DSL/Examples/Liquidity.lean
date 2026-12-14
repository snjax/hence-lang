import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- Two ERC-20s and transferable LP units. Token balances in excess of
   recorded reserves never enter the pricing equations. The depositor
   selects the exact shares and bounds both charges. -/
contract Liquidity {
  guard transient
  endpoint Asset using TokenABI certified Token
  links distinct { pool: address assetA: Asset assetB: Asset }
  entity Provider(owner: address) { units: Nat }
  state reserveA: Nat
  state reserveB: Nat
  state shares: Nat

  invariant sum(Provider.units) = shares

  event Swap(indexed address, indexed address, Nat, Nat)
  event Seed(indexed address, Nat, Nat)
  event Provided(indexed address, Nat, Nat, Nat)
  event Removed(indexed address, Nat, Nat, Nat)
  event Transfer(indexed address, indexed address, Nat)

  transition collect(asset: Asset, amount: Nat) {
    require call asset.transferFrom(msg.sender, pool, amount)
  }

  external seed(a: Nat, b: Nat) {
    require shares == 0
    require a > 0
    require b > 0
    require msg.sender != zero
    require msg.sender != pool
    let lp = Provider(msg.sender)
    collect(assetA, a)
    collect(assetB, b)
    lp.units = a
    shares = a
    reserveA = a
    reserveB = b
    emit Seed(lp, a, b)
  }

  external provide(units: Nat, maxA: Nat, maxB: Nat) {
    require shares > 0
    require units > 0
    require units <= 10^36 - shares
    require msg.sender != zero
    require msg.sender != pool
    let lp = Provider(msg.sender)
    let a = (reserveA * units + shares - 1) / shares
    let b = (reserveB * units + shares - 1) / shares
    require a <= maxA
    require b <= maxB
    collect(assetA, a)
    collect(assetB, b)
    lp.units += units
    shares += units
    reserveA += a
    reserveB += b
    emit Provided(lp, units, a, b)
  }

  external remove(units: Nat, minA: Nat, minB: Nat) {
    let lp = Provider(msg.sender)
    require units > 0
    require units <= lp.units
    require msg.sender != zero
    require msg.sender != pool
    let a = reserveA * units / shares
    let b = reserveB * units / shares
    require a >= minA
    require b >= minB
    require a + b > 0
    require call assetA.transfer(msg.sender, a)
    require call assetB.transfer(msg.sender, b)
    lp.units -= units
    shares -= units
    reserveA -= a
    reserveB -= b
    emit Removed(lp, units, a, b)
  }

  external transfer(to: Provider, amount: Nat) {
    let src = Provider(msg.sender)
    require src != zero
    require to != zero
    require to != pool
    require amount <= src.units
    src.units = ?
    to.units += amount
    emit Transfer(src, to, amount)
    return true
  }

  external view reservesA() = reserveA
  external view reservesB() = reserveB
  external view totalShares() = shares
  external view balanceOf(lp: Provider) = lp.units

  transition exactInput(x: Nat, y: Nat, dx: Nat, minimum: Nat) {
    require x > 0
    require minimum > 0
    let net = 997 * dx
    let dy = net * y / (1000 * x + net)
    require dy >= minimum
    return dy
  }

  transition exactOutput(x: Nat, y: Nat, dy: Nat, maximum: Nat) {
    require x > 0
    require dy > 0
    require dy < y
    let dx = 1000 * x * dy / (997 * (y - dy)) + 1
    require dx <= maximum
    return dx
  }

  transition settle(input: Asset, output: Asset, dx: Nat, dy: Nat) {
    require msg.sender != pool
    collect(input, dx)
    require call output.transfer(msg.sender, dy)
    emit Swap(msg.sender, input, dx, dy)
  }

  external swapA(amount: Nat, minimum: Nat) {
    let dy = exactInput(reserveA, reserveB, amount, minimum)
    settle(assetA, assetB, amount, dy)
    reserveA += amount
    reserveB -= dy
    return dy
  }

  external swapB(amount: Nat, minimum: Nat) {
    let dy = exactInput(reserveB, reserveA, amount, minimum)
    settle(assetB, assetA, amount, dy)
    reserveB += amount
    reserveA -= dy
    return dy
  }

  external buyB(amount: Nat, maximum: Nat) {
    let dx = exactOutput(reserveA, reserveB, amount, maximum)
    settle(assetA, assetB, dx, amount)
    reserveA += dx
    reserveB -= amount
    return dx
  }

  external buyA(amount: Nat, maximum: Nat) {
    let dx = exactOutput(reserveB, reserveA, amount, maximum)
    settle(assetB, assetA, dx, amount)
    reserveB += dx
    reserveA -= amount
    return dx
  }
}

link Liquidity nonzero outsideCancunPrecompiles { pool := 256, assetA := 30, assetB := 40 }

end FormalEVM.DSL.Examples
