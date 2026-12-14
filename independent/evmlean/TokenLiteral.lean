import TokenLink
import TokenBytes

namespace FormalEVM.Bridge.ERC20

set_option maxRecDepth 4096

/-- The byte arrays from backend/token.*.hex must coincide with the literals
    in the independently compiled high-level certificate. -/
theorem classified : Classified Slots.Token.Runtime.rt :=
  runtime Slots.Token.Runtime.equivalent rfl

theorem initializes : Initializes Slots.Token.Creation.rt :=
  creation Slots.Token.Creation.equivalent rfl

end FormalEVM.Bridge.ERC20
