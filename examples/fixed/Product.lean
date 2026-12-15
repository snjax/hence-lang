import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
import FormalEVM.DSL.Fixed.CheckedMath
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  external transferFrom(address, address, uint256) : bool
  external transfer(address, uint256) : bool
}

contract Product (s, msg) {
  state coinX, coinY, x, y : Nat
  invariant s.coinX < 2^160
  invariant s.coinY < 2^160
  constructor(first : address, second : address) => return {coinX := first, coinY := second}
  view reserveX() : uint256 => s.x
  view reserveY() : uint256 => s.y
  external supply(ax : uint256, ay : uint256) => do
    requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, ax)
    requireTrue s.coinY Asset.transferFrom(msg.sender, msg.self, ay)
    update s { x += ax, y += ay }
  external sellX(dx : uint256, minY : uint256) => do
    let nextX ← checked (s.x + dx)
    let dy ← checked (dx * s.y / nextX)
    require (0 < dy ∧ minY ≤ dy)
    requireTrue s.coinX Asset.transferFrom(msg.sender, msg.self, dx)
    requireTrue s.coinY Asset.transfer(msg.sender, dy)
    update s { x = nextX, y -= dy }
  external sellY(dy : uint256, minX : uint256) => do
    let nextY ← checked (s.y + dy)
    let dx ← checked (dy * s.x / nextY)
    require (0 < dx ∧ minX ≤ dx)
    requireTrue s.coinY Asset.transferFrom(msg.sender, msg.self, dy)
    requireTrue s.coinX Asset.transfer(msg.sender, dx)
    update s { y = nextY, x -= dx }
}
