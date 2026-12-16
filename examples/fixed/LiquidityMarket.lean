import FormalEVM.DSL.Fixed.CheckedMax
import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view totalSupply() : uint256
  view balanceOf(address) : uint256
  external transfer(address, uint256) : bool
  external transferFrom(address, address, uint256) : bool
}

contract LiquidityMarket (s, msg) {
  state coinX, coinY, shares : address
  state supply : Nat

  constructor(token : address, other : address, lp : address) => do
    require (token ≠ other)
    require (token ≠ lp)
    require (other ≠ lp)
    return { coinX := token, coinY := other, shares := lp }

  internal price(first, reserve, received) : Nat => do
    let net ← checked (received * 997)
    let dy ← checkedMax (dy ≤ reserve ∧ (first * 1000 + net) * (reserve - dy) ≥ first * 1000 * reserve)
    return dy
  internal quote(input, output, n) : Nat => do
    let first ← readFrom input Asset.balanceOf(msg.self)
    require (0 < first)
    let reserve ← readFrom output Asset.balanceOf(msg.self)
    price(first, reserve, n)
  internal exchange(input, output, n, minimum) => do
    let first ← readFrom input Asset.balanceOf(msg.self)
    require (0 < first)
    let reserve ← readFrom output Asset.balanceOf(msg.self)
    requireTrue input Asset.transferFrom(msg.sender, msg.self, n)
    let last ← readFrom input Asset.balanceOf(msg.self)
    let received ← checked (last - first)
    let dy ← price(first, reserve, received)
    require (0 < dy ∧ minimum ≤ dy)
    requireTrue output Asset.transfer(msg.sender, dy)
    unchanged s

  view totalShares() : uint256 => s.supply

  external seed(ax : uint256, ay : uint256) => do
    require (s.supply = 0 ∧ 0 < ax ∧ 0 < ay)
    let inventory ← readFrom s.shares Asset.balanceOf(msg.self)
    let capacity ← readFrom s.shares Asset.totalSupply()
    require (inventory = capacity)
    requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, ax)
    requireTrue s.coinY Asset.transferFrom(msg.sender, msg.self, ay)
    requireTrue s.shares Asset.transfer(msg.sender, ax)
    update s { supply = ax }

  external addLiquidity(minted : uint256, maxX : uint256, maxY : uint256) => do
    require (0 < s.supply ∧ 0 < minted)
    let x ← readFrom s.coinX Asset.balanceOf(msg.self)
    let y ← readFrom s.coinY Asset.balanceOf(msg.self)
    let ax ← checkedMin (minted * x ≤ ax * s.supply)
    let ay ← checkedMin (minted * y ≤ ay * s.supply)
    require (ax ≤ maxX ∧ ay ≤ maxY)
    requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, ax)
    requireTrue s.coinY Asset.transferFrom(msg.sender, msg.self, ay)
    requireTrue s.shares Asset.transfer(msg.sender, minted)
    update s { supply += minted }

  external removeLiquidity(burned : uint256, minX : uint256, minY : uint256) => do
    require (0 < burned ∧ burned ≤ s.supply)
    let x ← readFrom s.coinX Asset.balanceOf(msg.self)
    let y ← readFrom s.coinY Asset.balanceOf(msg.self)
    let ax ← checkedMax (ax * s.supply ≤ burned * x)
    let ay ← checkedMax (ay * s.supply ≤ burned * y)
    require (0 < ax ∧ 0 < ay ∧ minX ≤ ax ∧ minY ≤ ay)
    requireTrue s.shares Asset.transferFrom(msg.sender, msg.self, burned)
    requireTrue s.coinX Asset.transfer(msg.sender, ax)
    requireTrue s.coinY Asset.transfer(msg.sender, ay)
    update s { supply -= burned }

  view quoteX(n : uint256) : uint256 => quote(s.coinX, s.coinY, n)
  view quoteY(n : uint256) : uint256 => quote(s.coinY, s.coinX, n)
  external sellX(n : uint256, minY : uint256) => exchange (s.coinX, s.coinY, n, minY)
  external sellY(n : uint256, minX : uint256) => exchange (s.coinY, s.coinX, n, minX)
}
