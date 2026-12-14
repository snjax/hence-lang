import FormalEVM.DSL.Contracts.Flash

namespace FormalEVM.DSL.Examples
open scoped FormalEVM.DSL.Syntax

link Flash nonzero outsideCancunPrecompiles { lender := 256, asset := 30 }

contract Quote {
  endpoint Asset using TokenABI assuming ExactBalance
  external read(asset: Asset, owner: address) {
    let quantity: Nat = call asset.balanceOf(owner)
    return quantity
  }
}

end FormalEVM.DSL.Examples
