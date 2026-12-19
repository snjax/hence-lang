import Pure
import Hence.EVM.Replay

namespace Hence.Bridge.Pure
open Hence.EVM

/-- The reference interpreter itself satisfies the invoice for each frame. -/
def Implements (code : Bytes) (quote : Input → Bill) : Prop :=
  ∀ s : Ethereum.State, Entry code s → ∀ fuel, gas s < fuel →
    Matches s ((quote (input s)).settle (gas s)) (reference s fuel)

theorem Equivalent.certifies {code : Bytes} (p : Equivalent code) {quote : Input → Bill}
    (actual : ∀ i g, run code i g = (quote i).settle g) : Implements code quote := by
  intro s h f k
  rw [← actual]
  exact p s h f k

end Hence.Bridge.Pure
