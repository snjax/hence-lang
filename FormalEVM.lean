import FormalEVM.Stable.System
import FormalEVM.Stable.Prelude
import FormalEVM.Stable.Price
import FormalEVM.Stable.SwapCalls
import FormalEVM.Stable.SeedCalls
import FormalEVM.Upgrade.Proxy.Execute
import FormalEVM.Stable.CalcPaths
import FormalEVM.Stable.Pay
import FormalEVM.Stable.Roots
import FormalEVM.Stable.SeedPackets
import FormalEVM.Stable.Reserves
import FormalEVM.Stable.Paid
import FormalEVM.Stable.Financed
import FormalEVM.Stable.Lock
import FormalEVM.Stable.SwapPackets
import FormalEVM.Stable.CompareY
import FormalEVM.Stable.Compare
import FormalEVM.Stable.Hint
import FormalEVM.Stable.PayPaths
import FormalEVM.Stable.SetupPaths
import FormalEVM.Stable.PredicatePaths
import FormalEVM.Stable.HintPaths
import FormalEVM.Stable.SeedEntry
import FormalEVM.Stable.Loop
import FormalEVM.Stable.PriceSpec
import FormalEVM.Stable.Response
import FormalEVM.Stable.RouteEntry
import FormalEVM.Stable.Check
import FormalEVM.Upgrade.Proxy.Invoke
import FormalEVM.Stable.ViewWorld
import FormalEVM.Stable.Call
import FormalEVM.Upgrade.Second.Methods
import FormalEVM.Upgrade.Proxy.Code
import FormalEVM.Stable.Child
import FormalEVM.Stable.Entry
import FormalEVM.Stable.Deployment
import FormalEVM.Certificates.Add
import FormalEVM.Certificates.Sub
import FormalEVM.Certificates.Mul
import FormalEVM.Certificates.Div
import FormalEVM.DSL.Examples.TokenProof
import FormalEVM.DSL.Examples.Quota
import FormalEVM.World.Examples.Oracle
import FormalEVM.World.Examples.Flash
import FormalEVM.World.Examples.FlashWire
import FormalEVM.World.Examples.Quota
import FormalEVM.DSL.Examples.TokenChecks
import FormalEVM.DSL.Examples.TokenComplete
import FormalEVM.DSL.Examples.FlashChecks
import FormalEVM.DSL.Examples.V1Checks
import FormalEVM.Token.Decode
import FormalEVM.Token.ReadProof
import FormalEVM.Token.Cells
import FormalEVM.Proof.Segments
import FormalEVM.World.Examples.Calls
import FormalEVM.World.Examples.ExternalAdd
import FormalEVM.Token.Metadata
import FormalEVM.Proof.Blocks
import FormalEVM.Token.Creation
import FormalEVM.Token.Log
import FormalEVM.Token.AddressErrors
import FormalEVM.Token.MovePaths
import FormalEVM.Token.Transfer
import FormalEVM.Token.TransferFrom
import FormalEVM.Token.QueryReceipt
import FormalEVM.Token.Approve
import FormalEVM.Proof.Deployment
import FormalEVM.Token.Deployment
import FormalEVM.DSL.Examples.Stable
import FormalEVM.DSL.Examples.StableAccounting
import FormalEVM.DSL.Examples.BoundaryChecks
import FormalEVM.DSL.Examples.StableComplete
import FormalEVM.World.Execution
import FormalEVM.Token.History
import FormalEVM.Token.Scope
import FormalEVM.World.ExecutionStorage
import FormalEVM.V1.Certified
import FormalEVM.Token.MoveBound
import FormalEVM.Upgrade.History
import FormalEVM.Stable.Arithmetic
import FormalEVM.Stable.Code
import FormalEVM.V1.Code
import FormalEVM.V1.Guard
import FormalEVM.V1.Model
import FormalEVM.V1.QuoteMath
import FormalEVM.V1.QuotePaths
import FormalEVM.V1.Deployment
import FormalEVM.V1.Entry
import FormalEVM.V1.ViewWorld
import FormalEVM.V1.QuoteEntry
import FormalEVM.V1.CallProof
import FormalEVM.V1.Custody
import FormalEVM.V1.CommitWorld
import FormalEVM.V1.CheckedCall
import FormalEVM.V1.SeedEntry
import FormalEVM.DSL.Examples.Arithmetic
import FormalEVM.Token.External
import FormalEVM.DSL.Examples.StableChecks
import FormalEVM.DSL.Examples.StableTotal

namespace FormalEVM.Certificates.Add

/-- Bind the certified arithmetic image to an external code address.
    The selector, data, value, caller and gas of the child frame are unrestricted. -/
theorem linked {S O : Type} {installed : S → World.Address → EVM.Bytes}
    {addr : World.Address} (atAddr : ∀ s, installed s addr = rt) :
    World.Certified (World.Pure.machine (O := O) installed)
      (fun _ f => f.codeAt = addr) rt
      (World.Pure.spec (Proof.quote 0x771602f7 method 89 81)) :=
  World.Pure.atTarget certified.call atAddr

end FormalEVM.Certificates.Add
