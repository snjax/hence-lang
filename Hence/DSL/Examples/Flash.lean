import Hence.DSL.Contracts.Flash

namespace Hence.DSL.Examples
open scoped Hence.DSL.Syntax

link Flash nonzero outsideCancunPrecompiles { lender := 256, asset := 30 }

contract Quote {
  endpoint Asset using TokenABI assuming ExactBalance
  external read(asset: Asset, owner: address) {
    let quantity: Nat = call asset.balanceOf(owner)
    return quantity
  }
}

end Hence.DSL.Examples
