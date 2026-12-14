import FormalEVM.Market.Setup
import FormalEVM.Market.Views
import FormalEVM.Exchange.Ledger
import FormalEVM.Exchange.Frame
import FormalEVM.World.GatedStorage

namespace FormalEVM.Market
open Exchange
open EVM IR
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000

variable {live : LP.Scope} {s : DSL.State} {st : Storage.State} {e : Storage.Env} {i : Input}
  {m : Method} {k : Token.Method}

theorem ledger (link : inherited m = some k) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) (sep : LP.Separate live)
    (used : Uses live e i m) : VerifiedFrom origin code live e i m st s := by
  have lp := lpOK ok link
  refine verifiedLedger link ok who v rep ?_
  have p := decode ok e st
  cases m <;> simp [inherited] at link
  all_goals subst k; rw [LP.result]
  · exact LP.totalSupply fragment.toShared p v.lp rep.lp
  · exact LP.balanceOf fragment.toShared p lp v.lp rep.lp
  · exact LP.allowance fragment.toShared p v.lp rep.lp used
  · exact LP.transfer fragment.toShared p lp v.lp rep.lp who
  · exact LP.approve fragment p v.lp rep.lp sep used
  · exact LP.transferFrom fragment p lp v.lp rep.lp sep used

theorem localVerified (internal : localCall m) (ok : Decodes m i) (who : e.caller < 2^160)
    (v : DSL.Exchange.Valid s) (rep : Represents live st s) (sep : LP.Separate live)
    (used : Uses live e i m) : VerifiedFrom origin code live e i m st s := by
  cases m with
  | setup => exact setup ok who v rep
  | factoryAddress => exact factoryAddress ok who v rep
  | tokenAddress => exact tokenAddress ok who v rep
  | name => exact name ok who v rep
  | symbol => exact symbol ok who v rep
  | decimals => exact decimals ok who v rep
  | totalSupply | balanceOf | allowance | transfer | approve | transferFrom =>
    exact ledger rfl ok who v rep sep used
  | _ => contradiction

end FormalEVM.Market
