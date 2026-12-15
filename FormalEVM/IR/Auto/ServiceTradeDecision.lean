import FormalEVM.IR.Auto.ServicePriceLimits
import FormalEVM.DSL.Exchange.Trade.Spec

/-! Relate a verified price decision to the normalized trade semantics.
    The rule is independent of the ABI method name, payment success and
    frame mode. It preserves earlier effects and agrees on malformed reply lists. -/
namespace FormalEVM.IR.Auto.ServicePriceLimits
open EVM World.Execution DSL.Exchange.Full
open DSL.Exchange.Full.Liquidity (Trace Verdict stop)
open DSL.Service (Answer)

attribute [local irreducible] Trade.sellETH Trade.sellToken Trade.pay stop

/-- Interpret the decision operands directly. A refund goes to the caller,
    then the tokens go to the designated recipient. Only an empty input
    suppresses the token purchase return word. -/
def Decision.interpret (a : DSL.Ambient) (s : DSL.State) (caller to : Nat) (i : Input)
    (static : Bool) (rs : List Answer) (tr : Trace) : Decision → Verdict
  | .denied => stop s rs tr
  | .token bought sold x =>
    Trade.sellETH s static caller to sold bought (if i.data.length = 0 then [] else [x]) rs tr
  | .refund spent =>
    Trade.pay s static rs tr caller (i.value - spent)
      (Trade.sellETH s static caller to spent (read 32 (i.data.drop 4))
        (if i.data.length = 0 then [] else [spent]))
  | .eth sold bought x => Trade.sellToken a s static caller to sold bought x rs tr

/-- Only the ETH exact-input route uses the saved limit. The other routes
    read their actual bound from CALLVALUE or the second calldata word. -/
theorem matchesTrade (a : DSL.Ambient) (s : DSL.State) (caller : Nat) (d : Snapshot)
    (t : Trade.Trade)
    (amount : t.amount = ServicePriceInputs.amount d t.direction t.exact)
    (positive : 0 < t.amount)
    (tokenLimit : t.direction = .tokenToEth → t.limit = read 32 (d.input.data.drop 36))
    (etherLimit : t.direction = .ethToToken → t.exact = .output → t.limit = d.input.value)
    (silent : t.silent = true ↔ d.input.data.length = 0)
    (static : Bool) (rs : List Answer) (tr : Trace) (x : Nat) :
    (choose d.input x t.limit t.direction t.exact).2.interpret a s caller t.recipient
      d.input static rs tr = Trade.settle a s caller t static rs tr x := by
  have named : t.exact = .output → d.input.data.length ≠ 0 := by
    intro exactOut empty
    rw [amount] at positive
    simp only [ServicePriceInputs.amount,exactOut,List.length_eq_zero_iff.mp empty] at positive
    cases dir : t.direction <;> rw [dir] at positive <;>
      exact (by decide : ¬ 0 < read 32 []) positive
  cases dir : t.direction <;> cases ex : t.exact <;>
    simp [dir,ex,ServicePriceInputs.amount,ServicePriceInputs.fromValue] at amount tokenLimit etherLimit named <;>
    simp only [Trade.settle,dir,ex,amount,silent,choose] <;>
    (repeat' split) <;> simp [Decision.interpret, *] <;> omega

end FormalEVM.IR.Auto.ServicePriceLimits
