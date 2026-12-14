import FormalEVM.World.Calls
import FormalEVM.DSL.Examples.V1
import FormalEVM.DSL.Examples.Liquidity
import FormalEVM.DSL.Examples.Stable
import FormalEVM.DSL.Examples.Flash

namespace FormalEVM.DSL.Examples.LinkChecks
open scoped FormalEVM.DSL.Syntax
set_option maxHeartbeats 5000000

example (roles : List World.Address) :
    Syntax.addressPolicy (roles.map Fin.val) true true = true ↔
      ∀ a ∈ roles, a.val ≠ 0 ∧ World.Calls.precompile a = false := by
  simp [Syntax.addressPolicy,World.Calls.precompile]
  constructor <;> intro h a ha <;> specialize h a ha <;> omega

/- Bindings are immutable and named. Reordering the fields or changing only
   the binding name leaves the entire contract definitionally equal. -/
link V1 as OriginalV1 { assetB := 40, assetA := 30, pool := 256 }
link Stable as OriginalStable { coinC := 50, pool := 257, coinB := 40, coinA := 30 }
link Flash as OriginalFlash { asset := 30, lender := 256 }
example : OriginalV1 = V1 := rfl
link V1 as DefaultV1 { pool := 256, assetA := 30, assetB := 40 } with netPermille := 997
link V1 as PricedV1 { pool := 256, assetA := 30, assetB := 40 } with netPermille := 995
example : DefaultV1 = V1 := rfl
example : PricedV1.abi = V1.abi := rfl
example : PricedV1.links.addresses = V1.links.addresses := rfl
example : PricedV1 ≠ V1 := by decide +kernel

link Liquidity as DefaultLiquidity { pool := 256, assetA := 30, assetB := 40 } with netPermille := 997
link Liquidity as PricedLiquidity { pool := 256, assetA := 30, assetB := 40 } with netPermille := 995
example : DefaultLiquidity = Liquidity := rfl
example : PricedLiquidity.abi = Liquidity.abi := rfl
example : PricedLiquidity.links.addresses = Liquidity.links.addresses := rfl
example : PricedLiquidity ≠ Liquidity := by decide +kernel

contract Ratio {
  parameter multiplier = 3
  parameter divisor = 2
  links { owner: address }
  external pure scale(x: Nat) = x * multiplier / divisor
}
link Ratio as Named { owner := 7 } with divisor := 5 with multiplier := 12
link Ratio as Partial { owner := 7 } with multiplier := 7
example : Named = Ratio.bind ⟨7⟩ (by decide +kernel) 12 5 := rfl
example : Partial = Ratio.bind ⟨7⟩ (by decide +kernel) 7 2 := rfl

/-- error: parameters require a linked family -/
#guard_msgs in
contract Unlinked { parameter numerator = 3 }

example : OriginalStable = Stable := rfl
example : OriginalFlash = Flash := rfl

link V1 as OtherV1 nonzero outsideCancunPrecompiles { pool := 300, assetA := 71, assetB := 72 }
link Stable as OtherStable nonzero outsideCancunPrecompiles {
  pool := 301, coinA := 71, coinB := 72, coinC := 73
}
link Flash as OtherFlash nonzero outsideCancunPrecompiles { lender := 302, asset := 71 }

example : OtherV1.abi = V1.abi := rfl
example : OtherStable.abi = Stable.abi := rfl
example : OtherFlash.abi = Flash.abi := rfl

private def pull : Signature := ⟨"transferFrom",[.address,.address,.uint],.bool,.nonpayable⟩
private def collect (asset pool amount : Nat) : Effect :=
  .call asset pull [5,pool,amount] (.certified "Token") .closed (.returned 1)

private def effects (c : Contract) (method : String) (args : List Nat) (count : Nat) :=
  ((c.method method).bind fun m =>
    m.execute {sender := 5,args} (List.replicate count (.returned 1))).map (·.trace)

example : effects OtherV1 "seed" [5,9] 2 =
    some [collect 71 300 5, collect 72 300 9, .log "Seed" [5,5,9]] := by decide +kernel

example : effects OtherStable "seed" [2] 3 =
    some [collect 71 301 (2*10^12), collect 72 301 2, collect 73 301 2,
      .log "Seed" [5,6*10^12]] := by decide +kernel

example : effects OtherFlash "repay" [120] 1 = some [collect 71 302 120] := by decide +kernel

/- Independently elaborate the old literal spelling to check that an address
   binding does not insert any checks, storage, inputs or new actions. -/
interface API { view whereTo(): address }
contract Origin implements API {
  const owner = address(17)
  external view whereTo() = owner
}
contract Configurable implements API {
  links { owner: address other: address }
  external view whereTo() = owner
}
link Configurable { owner := 17, other := 17 }
example : Configurable = {Origin with name := "Configurable"} := rfl
example : Configurable.implementsABI API = true := Configurable.abiChecked
link Configurable as Ordinary { owner := 0, other := 10 }
link Configurable as AtMaximum { owner := 0xffffffffffffffffffffffffffffffffffffffff, other := 0 }
example : Ordinary.links.owner = 0 := rfl
example : AtMaximum.links.owner = 2^160-1 := rfl

example : (V1.Links.mk 30 30 40).valid = false := by decide +kernel
example : (Stable.Links.mk 11 12 13 13).valid = false := by decide +kernel
example : (Flash.Links.mk 30 30).valid = false := by decide +kernel
example : (Configurable.Links.mk 0 (2^160)).valid = false := by decide +kernel

/--
error: Tactic `decide` proved that the proposition
  «links».valid = true
is false
-/
#guard_msgs in
link Flash as SameAddress { asset := 30, lender := 30 }

/-- error: zero address excluded by link policy -/
#guard_msgs in
link Flash as Empty nonzero { lender := 0, asset := 30 }

/-- error: Cancun precompile excluded by link policy -/
#guard_msgs in
link Flash as Reserved outsideCancunPrecompiles { asset := 30, lender := 10 }

/-- error: address exceeds 160 bits -/
#guard_msgs in
link Flash as Oversized { lender := 0x10000000000000000000000000000000000000000, asset := 30 }

/-- error: a linked role must be an address, endpoint or entity -/
#guard_msgs in
contract NotAddress { links { amount: Nat } }

/-- error: state shadows a binding -/
#guard_msgs in
contract Duplicate { links { cash: address } state cash: address }

end FormalEVM.DSL.Examples.LinkChecks
