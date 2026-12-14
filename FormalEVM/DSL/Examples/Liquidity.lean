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
  state reserveA, reserveB, shares: Nat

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
    require shares == 0 && a > 0 && b > 0
    require msg.sender != zero && msg.sender != pool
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
    require shares > 0 && units > 0 && units <= 10^36 - shares
    require msg.sender != zero && msg.sender != pool
    let lp = Provider(msg.sender)
    let a = (reserveA * units + shares - 1) / shares
    let b = (reserveB * units + shares - 1) / shares
    require a <= maxA && b <= maxB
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
    require units > 0 && units <= lp.units
    require msg.sender != zero && msg.sender != pool
    let a = reserveA * units / shares
    let b = reserveB * units / shares
    require a >= minA && b >= minB && a + b > 0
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
    require src != zero && to != zero && to != pool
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
    require x > 0 && minimum > 0
    let net = 997 * dx
    let dy = net * y / (1000 * x + net)
    require dy >= minimum
    return dy
  }

  transition exactOutput(x: Nat, y: Nat, dy: Nat, maximum: Nat) {
    require x > 0 && dy > 0 && dy < y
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

  transition sell(input: Asset, output: Asset, x: storage Nat, y: storage Nat,
                  amount: Nat, minimum: Nat) {
    let dy = exactInput(x, y, amount, minimum)
    settle(input, output, amount, dy)
    x += amount
    y -= dy
    return dy
  }

  transition buy(input: Asset, output: Asset, x: storage Nat, y: storage Nat,
                 amount: Nat, maximum: Nat) {
    let dx = exactOutput(x, y, amount, maximum)
    settle(input, output, dx, amount)
    x += dx
    y -= amount
    return dx
  }

  external swapA(amount: Nat, minimum: Nat) = sell(assetA, assetB, reserveA, reserveB, amount, minimum)
  external swapB(amount: Nat, minimum: Nat) = sell(assetB, assetA, reserveB, reserveA, amount, minimum)
  external buyB(amount: Nat, maximum: Nat) = buy(assetA, assetB, reserveA, reserveB, amount, maximum)
  external buyA(amount: Nat, maximum: Nat) = buy(assetB, assetA, reserveB, reserveA, amount, maximum)
}

link Liquidity nonzero outsideCancunPrecompiles { pool := 256, assetA := 30, assetB := 40 }

end FormalEVM.DSL.Examples
