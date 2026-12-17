import FormalEVM.IR.Auto.Batch.LedgerCatalog
import FormalEVM.DSL.LP.Source

/-! Universal visit catalog for the standalone historical liquidity token. -/
namespace FormalEVM.LP.External
open EVM IR.Auto.Batch World.Execution
set_option maxRecDepth 16000
set_option maxHeartbeats 250000

def profile : Leaf.Profile LP.Scope :=
  ⟨code, DSL.LP.contract, fun live s st => DSL.LP.Valid s ∧ Represents live st s,
   Emitted, write 32, reserve⟩

theorem receipt {j : State} {f : World.Frame} {live : LP.Scope} {s : DSL.State} {ans : Leaf.Result}
    {m : Token.Method}
    (native : World.Calls.precompile f.codeAt = false) (installed : j.ledger.code f.codeAt = code)
    (real : Realizes live (context j f) (World.Pure.input f) m (project j f.owner) s ans) :
    Leaf.Receipt (profile.repr live) (profile.events (context j f) (project j f.owner))
      profile.output profile.cap j f s ans := by
  lift_realized real using native,installed

def plain := profile.atScope Leaf.Ledger.pairs
def catalog : Leaf.Catalog Unit := (plain.catalog (fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩)
  (ledger_rows LP DSL.LP [totalSupply,balanceOf,allowance,transfer,decimals])).includeSpecial
    (bytes32_rows LP DSL.LP [name,symbol])

def withKeys (d : Leaf.Ledger.Domain) : Leaf.Catalog Unit :=
  ((profile.atScope d.live).catalog (fun _ _ _ _ h same => ⟨h.1,h.2.same same⟩)
    (ledger_rows LP DSL.LP [totalSupply,balanceOf,allowance,transfer,decimals,approve,transferFrom] within d using [FormalEVM.LP.Segments])).includeSpecial
      (bytes32_rows LP DSL.LP [name,symbol] within d)

end FormalEVM.LP.External
