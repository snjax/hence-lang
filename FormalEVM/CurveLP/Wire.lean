import FormalEVM.IR.Auto.Batch.LedgerWire
import FormalEVM.CurveLP.RejectAddress
import FormalEVM.CurveLP.Catalog

namespace FormalEVM.CurveLP.External
open IR.Auto.Batch Leaf.Ledger
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem rejection : Leaf.Ledger.Rejects code (fun f =>
    ¬ Accepts .set_name (World.Pure.input f) ∧ ¬ JournalReplay.allows (headers withKeys) f) :=
  Wire.certify (signature := method) (shared := shared) (callback := .set_name)
    (guarded := [.set_minter,.mint,.burnFrom]) (hs := headers withKeys) exhaustive
    (by unfold Wire.listed; decide +kernel) (by unfold Wire.covered; decide +kernel)
    (fun i bad e s => ⟨_,unknown i bad e s⟩)
    (fun ok bad e s => ⟨_,dirty ok bad e s⟩)
    (fun which ok bad => rejectAddress which ok bad)

end FormalEVM.CurveLP.External
