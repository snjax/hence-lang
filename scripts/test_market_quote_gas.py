"""Check quote funding against the interpreter on a generated Market certificate."""
import subprocess

import market_quotes
import market_replay as replay


MODULE = "FormalEVM.IR.Auto.ServiceQuoteGas"

CHECKS = """
open IR.Auto.ServiceQuotes World.Execution
#check prices.execution.funded
#check prices.execution.fundedAll
#check prices.execution.unpriced

def simulateQuote (r : IR.Auto.QuoteReplay.Route) (asset : EVM.Bytes) (gas : Nat)
    (warm := false) (lock value depth := 0) (args := EVM.write 32 5) :
    Option (World.Exit × Nat) :=
  let j : State :=
    {ledger := {state := {current := fun _ _ => 400, transient := fun _ _ => lock},
                balance := fun _ => 20,
                code := fun a => if a = 400 then asset else if a = 200 then code else []},
     warm := fun _ => warm, warmSlot := fun _ _ => warm, depth}
  let f : World.Frame := ⟨200,200,100,value,EVM.write 4 r.entry.tag ++ args,gas,true⟩
  (run j f).map fun o => (o.exit,o.gasLeft)

def quoteChecks (r : IR.Auto.QuoteReplay.Route) : Bool := Id.run do
  let reply : EVM.Bytes := [96,60,95,82,96,32,95,243]
  -- PUSH1 60, PUSH0, MSTORE (including expansion), PUSH1 32, PUSH0, RETURN.
  let cost := 3+2+6+3+2
  let exact := budget plan r (some (cost,cost))
  let enough := budget plan r none
  let .success y := DSL.Exchange.ordered r.direction r.exact 20 60 5 | return false
  let ok := World.Exit.returned (EVM.write 32 y)
  -- GAS as the returned reserve makes the exact grant observable. A
  -- minimum of 640 dominates the small charge of 15 plus the continuation.
  let metered : EVM.Bytes := [90,95,82,96,32,95,243]
  let launch := budget plan r (some (640,15))
  let .success z := DSL.Exchange.ordered r.direction r.exact 20 (640-2) 5 | return false
  let denied := fun x : Option (World.Exit × Nat) => x.map Prod.fst == some (.reverted [])
  -- An exceptional child returns none of its grant. Only the EIP-150
  -- reserve remains, from which the caller spends 32 to reject the reply.
  let burn : EVM.Bytes := [95,95,85]
  let unsupported : EVM.Bytes := [0x41]
  return simulateQuote r reply exact == some (ok,0) &&
    simulateQuote r metered launch ==
      some (.returned (EVM.write 32 z),650 - 15 - 38 - priceBudget r) &&
    simulateQuote r reply (exact-1) == some (.exception,0) &&
    simulateQuote r reply exact true == some (ok,4500) &&
    simulateQuote r reply enough == some (ok,enough-exact) &&
    simulateQuote r burn enough == some (.reverted [],38 + priceBudget r - 32) &&
    (simulateQuote r unsupported enough).isNone &&
    [reply.set 1 0, reply.set 5 31, [95,95,253], []].all
      (fun asset => denied (simulateQuote r asset exact) && denied (simulateQuote r asset enough)) &&
    denied (simulateQuote r unsupported exact (lock := 1)) &&
    denied (simulateQuote r unsupported exact (value := 1)) &&
    denied (simulateQuote r unsupported exact (depth := 1024)) &&
    denied (simulateQuote r unsupported exact (args := [])) &&
    denied (simulateQuote r unsupported exact (args := EVM.write 32 0))

#guard quotes.all quoteChecks
#eval IO.println s!"Quote gas {quotes.map (fun r => (r.name,budget plan r (some (16,16)),budget plan r none))}"
#eval IO.println s!"Quote gas maxima {budgetAll plan quotes (some (16,16))}, {budgetAll plan quotes none}"
end FormalEVM.Candidate
"""


def main():
    replay.lake_build.build(MODULE, replay.BOOT, replay.MODULE)
    source = replay.DEFAULT.read_text()
    plan, = replay.market.trade_plans([source])
    code, labels, _ = replay.market.link_runtime(plan)
    text = "\n".join((f"import {MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels), CHECKS))
    try:
        report = replay.check(text)
    except subprocess.CalledProcessError as error:
        raise AssertionError(error.stdout + error.stderr) from error
    for line in report.stdout.splitlines():
        if line.startswith("Quote gas"):
            print(line)


if __name__ == "__main__":
    main()
