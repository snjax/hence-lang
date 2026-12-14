import FormalEVM.DSL
import FormalEVM.DSL.Examples.Interfaces

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

/- Uniswap V1 swap profile. Two ERC-20 assets, one genesis LP, no ETH,
   routing, deadlines, LP token transfer or later liquidity operations.
   The deployment profile binds the pool and both token addresses. -/
contract V1 {
  guard transient
  endpoint Asset using TokenABI certified Token
  links distinct { pool: address assetA: Asset assetB: Asset }
  entity Provider(owner: address) { units: Nat }
  state reserveA: Nat
  state reserveB: Nat
  state shares: Nat
  state initialB: Nat

  invariant sum(Provider.units) = shares
  invariant reserveA * reserveB >= shares * initialB

  event Swap(indexed address, indexed address, Nat, Nat)
  event Seed(indexed address, Nat, Nat)

  transition collect(asset: Asset, amount: Nat) {
    require call asset.transferFrom(msg.sender, pool, amount)
  }

  external seed(a: Nat, b: Nat) {
    require shares == 0
    require a > 0
    require b > 0
    require msg.sender != pool
    let lp = Provider(msg.sender)
    collect(assetA, a)
    collect(assetB, b)
    lp.units = a
    shares = a
    initialB = b
    reserveA = a
    reserveB = b
    emit Seed(lp, a, b)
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

link V1 nonzero outsideCancunPrecompiles { pool := 256, assetA := 30, assetB := 40 }

end FormalEVM.DSL.Examples
