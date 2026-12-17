import FormalEVM.Market.Delivery
import FormalEVM.DSL.Exchange.Sources
import FormalEVM.IR.Auto.ServiceEquiv

namespace FormalEVM.Market

/-- The three developer sources are elaborated together. Equality of the
standalone modules alone would miss a change to a lexical transition used
only in the extension. The lifetime theorem uses the same two images and a
model with provably identical routing, plans and admitted transitions. -/
structure ModelDelivery (lp base actions : List Nat) (create installed : EVM.Bytes) : Prop where
  token : DSL.Source.Translation lp DSL.LP.program
  exchange : DSL.Source.Translation base DSL.Exchange.program (DSL.Exchange.Full.dependencies lp base).base
  service : ∃ p, DSL.Service.Translation actions (DSL.Exchange.Full.dependencies lp base) p ∧
    DSL.Service.Equivalence p DSL.Exchange.Full.program
  certified : Delivery DSL.LP.raw DSL.Exchange.raw DSL.Exchange.Full.raw create installed

theorem modelDelivery {lp base actions : List Nat}
    (token : DSL.Source.Translation lp DSL.LP.program)
    (exchange : DSL.Source.Translation base DSL.Exchange.program (DSL.Exchange.Full.dependencies lp base).base)
    (ok : DSL.Service.Equivalence.accepts actions (DSL.Exchange.Full.dependencies lp base)
      DSL.Exchange.Full.program = true) :
    ModelDelivery lp base actions init code :=
  ⟨token,exchange,DSL.Service.Equivalence.accepted ok,delivery⟩

end FormalEVM.Market
