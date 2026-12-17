import FormalEVM.CurveLP.Wire
import FormalEVM.LP.Catalog

namespace FormalEVM.TestLedgerWire
open IR.Auto.Batch Leaf.Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

-- A second bytecode image, with bytes32 instead of dynamic metadata.
private theorem plain : Wire.listed (headers LP.External.withKeys) := by
  unfold Wire.listed
  decide +kernel

example : Leaf.Ledger.Rejects LP.code (fun f => ¬ JournalReplay.allows (headers LP.External.withKeys) f) := by
  intro f miss e s
  obtain ⟨cost,_,bill⟩ := LP.malformed _ (Wire.undecoded plain miss) e s
  exact ⟨cost,bill⟩

private def curve := headers CurveLP.External.withKeys

-- Dropping a row cannot turn a supported call into a certified rejection.
example : ¬ Wire.listed (curve.filter fun h => h.name != "approve") := by
  unfold Wire.listed
  decide +kernel

-- The issuer's additional methods must all have a proved address guard.
example : ¬ Wire.covered curve CurveLP.shared CurveLP.method .set_name [.mint,.burnFrom] CurveLP.all := by
  unfold Wire.covered
  decide +kernel

-- It is unsafe to treat the callback as a local no-argument method.
example : ¬ Wire.covered curve CurveLP.shared CurveLP.method .name
    [.mint,.burnFrom,.set_minter] CurveLP.all := by
  unfold Wire.covered
  decide +kernel

end FormalEVM.TestLedgerWire
