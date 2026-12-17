import FormalEVM.CurveLP.External
import FormalEVM.IR.Auto.Batch.LedgerCatalog

/-! The public history can include more LP selectors than the pool uses.
    Fixing all pairs makes approval reads total. No injectivity premise
    is needed because none of the six methods can write the table. -/
namespace FormalEVM.CurveLP.External
open IR.Auto.Batch
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

def allPairs : LP.Scope := Leaf.Ledger.pairs
def core : Leaf.Catalog LP.Scope :=
  ⟨profile,entries,fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩,
    Leaf.unrestricted,fun h mem j f _ => implemented h mem j f⟩

def catalog : Leaf.Catalog Unit := (core.atScope allPairs).add
  (ledger_rows CurveLP DSL.CurveLP [balanceOf,allowance,transfer])

def withKeys (d : Leaf.Ledger.Domain) : Leaf.Catalog Unit :=
  ((core.atScope d.live).restrict d.permit).add
    (ledger_rows CurveLP DSL.CurveLP [balanceOf,allowance,transfer,approve,transferFrom] within d using [FormalEVM.CurveLP.Segments])

end FormalEVM.CurveLP.External
