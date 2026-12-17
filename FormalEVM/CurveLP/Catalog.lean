import FormalEVM.CurveLP.External
import FormalEVM.CurveLP.ReadBlocks
import FormalEVM.IR.Auto.Batch.Metadata

/-! The public history can include more LP selectors than the pool uses.
    Fixing all pairs makes approval reads total. No injectivity premise
    is needed because none of the unscoped methods can write the table. -/
namespace FormalEVM.CurveLP.External
open IR.Auto.Batch
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def allPairs : LP.Scope := Leaf.Ledger.pairs
def core : Leaf.Catalog LP.Scope :=
  ⟨profile,entries,fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩,
    Leaf.unrestricted,fun h mem j f _ => implemented h mem j f,[]⟩

private def fields (live : LP.Scope) (permit : Leaf.Filter) :
    List (Leaf.Binding (profile.atScope live) permit) :=
  [stored_view CurveLP DSL.CurveLP minter using [FormalEVM.CurveLP.ReadBlocks],
   stored_view CurveLP DSL.CurveLP decimals using [FormalEVM.CurveLP.ReadBlocks]]

private def metadata (live : LP.Scope) : List (Leaf.Special (profile.atScope live)) :=
  [issuer_change CurveLP DSL.CurveLP set_minter using [FormalEVM.CurveLP.IssueBlocks],
   bounded_view CurveLP DSL.CurveLP name packed [name,symbol] using [FormalEVM.CurveLP.ReadBlocks],
   bounded_view CurveLP DSL.CurveLP symbol packed [name,symbol] using [FormalEVM.CurveLP.ReadBlocks]]

def catalog : Leaf.Catalog Unit :=
  (((core.atScope allPairs).add (ledger_rows CurveLP DSL.CurveLP [balanceOf,allowance,transfer])).add
    (fields allPairs Leaf.unrestricted)).includeSpecial (metadata allPairs)

def withKeys (d : Leaf.Ledger.Domain) : Leaf.Catalog Unit :=
  ((((core.atScope d.live).restrict d.permit).add
    (ledger_rows CurveLP DSL.CurveLP [balanceOf,allowance,transfer,approve,transferFrom] within d using [FormalEVM.CurveLP.Segments])).add
    (fields d.live d.permit)).includeSpecial (metadata d.live)

end FormalEVM.CurveLP.External
