import FormalEVM.Certificates.Add
import FormalEVM.Certificates.Sub
import FormalEVM.Certificates.Mul
import FormalEVM.Certificates.Div
import FormalEVM.DSL.Examples.TokenProof
import FormalEVM.DSL.Examples.Quota
import FormalEVM.World.Examples.Oracle
import FormalEVM.World.Examples.Flash
import FormalEVM.World.Examples.Quota
import FormalEVM.DSL.Examples.TokenChecks
import FormalEVM.DSL.Examples.Allowance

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
