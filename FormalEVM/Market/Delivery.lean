import FormalEVM.Market.Meter

namespace FormalEVM.Market
open World World.Execution
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000

/-- The verifier takes the three texts from the caller and both images
    from the package. The history also names the runtime installed by CREATE.
    The fee is for an empty access list plus its explicit surcharge. -/
structure Delivery (lp base actions : List Nat) (create installed : EVM.Bytes) : Prop where
  sources : lp = DSL.LP.raw ∧ base = DSL.Exchange.raw ∧ actions = DSL.Exchange.Full.raw
  shares : DSL.Source.Translation lp DSL.LP.program
  exchange : DSL.Source.Translation base DSL.Exchange.program DSL.Exchange.imports
  market : DSL.Service.Translation actions DSL.Exchange.Full.imports DSL.Exchange.Full.program
  wellFormed : DSL.Exchange.Full.program.valid = true
  surface : (Operation.all.map Operation.endpoint).Perm DSL.Exchange.Full.program.endpoints
  image : create = init ∧ installed = code
  one : Runtime
  metered : ∀ {live j f s} (h : Ready live j f s), Metered live j f s h.valid
  many : ∀ {scope : LP.Scope} {owner : Address} {qs : List Exchange.Invocation}
    {last : EVM.Storage.State} (sender gas : Nat) (access : EVM.Deployment.AccessList),
    742708 + EVM.Deployment.accessFee access ≤ gas → LP.Separate scope →
    Recorded scope owner (EVM.Deployment.initial owner.val access) qs last →
    EVM.Deployment.run create sender owner.val 0 gas access =
      .created installed (EVM.Deployment.initial owner.val access)
        (742708 + EVM.Deployment.accessFee access) ∧
    ∃ u, Audit scope DSL.empty qs u ∧ DSL.Exchange.Valid u ∧
      DSL.Ambient.Clean u ∧ Exchange.Represents scope last u

theorem delivery : Delivery DSL.LP.raw DSL.Exchange.raw DSL.Exchange.Full.raw init code :=
  ⟨⟨rfl,rfl,rfl⟩,DSL.LP.translated,DSL.Exchange.translated,DSL.Exchange.Full.translated,
    DSL.Exchange.Full.valid,Operation.surface,⟨rfl,rfl⟩,runtime,Ready.metered,lifetime⟩

end FormalEVM.Market

