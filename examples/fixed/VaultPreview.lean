import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Peer
open FormalEVM DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Vault {
  view balanceOf(address) : uint256
  view convertToAssets(uint256) : uint256
  view totalAssets() : uint256
}

contract VaultPreview (s, _msg) {
  state vault : address

  constructor(v : address) => return { vault := v }

  view remainingAssets(owner : address, redeemed : uint256) : uint256 => do
    let shares ← readFrom s.vault Vault.balanceOf(owner)
    let remaining ← checked (shares - redeemed)
    let assets ← readFrom s.vault Vault.convertToAssets(remaining)
    let total ← readFrom s.vault Vault.totalAssets()
    require (assets ≤ total)
    return assets
}
