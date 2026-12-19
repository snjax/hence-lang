import Lean.Elab.BuiltinTerm
import Hence.DSL.Source
import Hence.DSL.LP

namespace Hence.DSL.LP

def program : Source.Program := ⟨contract,["name","symbol"]⟩

/-- Every view in the LP semantics reports the ABI type in the original
    declaration, including the distinction between bytes32 and uint256. -/
theorem view_output (v : View) :
    ((contract.method v.method).map fun m => program.output m.toSignature) = some v.output := by
  cases v <;> rfl

/- Reify only the source bytes. The kernel gets a closed list of Nat
    literals and performs the entire parse and comparison with the model.
    The source regression checks this list against the file on disk. -/
set_option maxRecDepth 96000 in
def raw : List Nat := by_elab
  return Lean.toExpr ((include_str "../../../examples/historical/LiquidityToken.hence").toUTF8.data.toList.map UInt8.toNat)

set_option maxRecDepth 96000 in
set_option maxHeartbeats 48000000 in
theorem translated : Source.Translation raw program := ⟨by decide +kernel⟩

end Hence.DSL.LP
