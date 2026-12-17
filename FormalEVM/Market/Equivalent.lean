import FormalEVM.Market.Delivery
import FormalEVM.DSL.Exchange.Sources

namespace FormalEVM.Market

/-- The three developer sources are elaborated together. Equality of the
standalone modules alone would miss a change to a lexical transition used
only in the extension. The lifetime theorem applies to the same two images
and exactly the program obtained by linking those sources. -/
structure ModelDelivery (lp base actions : List Nat) (create installed : EVM.Bytes) : Prop where
  imports : DSL.Exchange.Full.Sources lp base actions DSL.Exchange.Full.raw
  service : DSL.Service.Translation actions (DSL.Exchange.Full.dependencies lp base)
    DSL.Exchange.Full.program
  certified : Delivery DSL.LP.raw DSL.Exchange.raw DSL.Exchange.Full.raw create installed

theorem modelDelivery {lp base actions : List Nat}
    (h : DSL.Exchange.Full.Sources lp base actions DSL.Exchange.Full.raw) :
    ModelDelivery lp base actions init code :=
  ⟨h, h.translation.mpr DSL.Exchange.Full.translated, delivery⟩

end FormalEVM.Market
