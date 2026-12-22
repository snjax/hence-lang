"""Check the fallback for a swap paying ETH to a second live Market pool."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import lake_build
import test_market_factory_history as factory
from bench import toolchain


CHECKS = r"""
open Market.FactoryHistory

private def expect (test : Bool) (msg : String) : Except String Unit :=
  unless test do throw msg

private def probes : Except String Unit := do
  let net : FactorySeries.Profile :=
    ⟨DSL.AtomicFactory.market,image1,Market.init,poolImage,factoryEntry,factorySite⟩
  let some issues := (registrations.zip (tokenSites.zip pools)).mapM (fun (r,a,p) => do
    let i ← AtomicFactory.request factorySite r
    return (⟨a,p,i⟩ : FactorySeries.Issue)) | throw "registration"
  let some j := FactoryStart.run (images factoryBoot net) initial launches creator tokenSites
    factorySite net.code | throw "deployment"
  let some k := FactorySeries.run net j issues | throw "publication"
  let [owner,peer] := pools | throw "two pools"
  let pl := plan k issues tokenSites
  let prior := activity.take 4  -- approve and seed both pools
  let some xs := FundedInputs.requests prior | throw "funding"
  let some (_,z) := driveJournal k xs | throw "prefix"
  let some last := prior.getLast? | throw "prefix time"
  let mut admitted := []
  for exactOut in [false,true] do
    for (dst,gas,slippage) in [(creator,350000,false),(peer,350000,false),
        (1,3000,false),(1,350000,true),(1,350000,false)] do
      let limit := if exactOut then (if slippage then 1 else 10^18)
                   else (if slippage then 10^20 else 1)
      let data := EVM.write 4 (if exactOut then 0xd4e4841d else 0x7237e031) ++
        [10^15,limit,2^64,dst.val].flatMap (EVM.write 32)
      let some i := ServiceReplay.Request.funded creator owner 0 data
        (ServiceReplay.Request.intrinsic data + gas) 13 last.now | throw "envelope"
      let who := Book.fromInputs creator pl (xs ++ [i])
      let check := Next.checkNext who owner z
      let context := s!"exactOut={exactOut} dst={dst.val} gas={gas} slippage={slippage}"
      expect (Next.eligible who owner z i && Next.classify (i.credit z) i.frame == .swap &&
        Next.checkSwap who owner z i == (dst == creator)) s!"static gate {context}"
      let forecast := Next.interaction who owner z i
      let real := run (i.credit z) i.frame
      if dst == 1 && !slippage && gas == 350000 then
        -- Reaching a precompile is unsupported. An earlier rejection with
        -- the very same destination is a defined transaction.
        expect (!check i && real.isNone && forecast.any Option.isNone) s!"unsupported {context}"
        expect (!Book.admitsInputs (roots k issues) pl creator tokenSites k (xs ++ [i])) "admission"
        continue
      let some (some o) := forecast | throw s!"forecast {context}"
      let some actual := real | throw s!"execution {context}"
      expect (check i && o.exit == actual.exit && o.gasLeft == actual.gasLeft &&
        o.observed == actual.observed) s!"receipt {context}"
      if dst == creator then
        expect o.exit.success "funded sale"
        continue
      admitted := admitted ++ [i]
      expect (!check {i with frame.codeAt := peer} &&
        !check {i with frame.value := z.ledger.balance creator + 1}) "eligibility"
      let some ([row],post) := driveJournal z [i] | throw "settlement"
      let bill := (i.limit - actual.gasLeft) * 13
      expect (!row.receipt.exit.success && bill > 0 &&
        post.ledger.balance creator + bill == z.ledger.balance creator &&
        [owner,peer,1].all (fun a => post.ledger.balance a == z.ledger.balance a) &&
        post.ledger.state.logs.isEmpty) s!"net rollback {context}"
      if dst == peer then
        let [_,child] := o.observed | throw "payment"
        expect (child.frame.owner == peer && child.frame.gas == 2300 && child.exit == .exception &&
          o.exit == .reverted [] && !Next.checkSale who tokenSites owner z i &&
          !Coverage.Suffix.checks 1 (i.credit z) i.frame) "stipend failure"
      else if slippage then
        expect (o.exit == .reverted [] && o.observed.length == 1) "price limit"
      else
        expect (o.exit == .exception && o.observed.isEmpty) "early gas failure"
  expect (admitted.length == 6 &&
    Book.admitsInputs (roots k issues) pl creator tokenSites k (xs ++ admitted)) "mixed schedule"

#eval show IO Unit from do
  match probes with
  | .error msg => throw (IO.userError msg)
  | .ok _ => IO.println "2 static sales, 6 additional receipts and 2 unsupported calls"
end Hence.Request
"""


def main():
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    with factory.chain.anvil() as node:
        data = factory.inputs(node)
    lake_build.build(*factory.MODULES)
    with TemporaryDirectory() as folder:
        path = Path(folder) / "MarketNextProbe.lean"
        path.write_text(data + CHECKS)
        lake_build.run(factory.ROOT, "env", "lean", "--trust=0", path, check=True)


if __name__ == "__main__":
    main()
