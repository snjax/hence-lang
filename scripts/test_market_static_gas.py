"""Exercise optional budgets for cold factory/peer reads in two generated layouts."""
import subprocess

import market_replay as replay
import test_market_route_settlement as route

MODULE = "FormalEVM.IR.Auto.ServiceStaticGas"


CHECKS = """
open ServiceStaticGas ServiceSwapGas
#check ServiceStaticGas.underSearch
#check ServiceStaticGas.underOutput

-- One scoped observation condition per successive read. No inequalities
-- between targets, and either or both costs can be unavailable.
example (c : Limits) (t registry peer : Address) (b d : ServiceQuotes.ChildBudget)
    (j : State) (p : Process) (k : StaticWord.Continuation) (tail : Nat)
    (a : c.bounded → b.isSome) (z : c.bounded → d.isSome)
    (next : ∀ q x, Funded c t q tail (k q x)) :
    let r := StaticWord.invoke j p registry [] [] fun q _ => StaticWord.invoke j q peer [] [] k
    Metered d peer r → Metered b registry r → Funded c t p (budget b (budget d tail)) r :=
  underInvoke (P:=Metered d peer) a fun _ _ => invoke z next

def priced : ServiceQuotes.ChildBudget := some (16,16)
def runAt (lookup : Bool) (gas : Nat) (test : EVM.Bytes) : Option Result := do
  let (cpu, token, peer) := setup lookup test
  let got ← simulate gas cpu token peer eval
  guard (simulate gas cpu token peer (model lookup) == some got)
  return got

def consistent (lookup : Bool) : Bool := Id.run do
  -- A clean zero factory address reaches the subsequent address check;
  -- a zero quote leaves the amount zero and still triggers a token read.
  let withTail := if lookup then searchBudget else outputBudget
  let high := withTail none 0
  let sufficient := withTail priced 0
  let some malformed := runAt lookup sufficient ((reply 7).set 5 31) | return false
  let some burn := runAt lookup high [95,86] | return false
  let some extra := runAt lookup (high * 3) [95,86] | return false
  let some low := runAt lookup 1 (reply 0) | return false
  let some ok := runAt lookup (withTail priced 60000) (reply 0) | return false
  let target : Address := if lookup then 400 else 500
  unless [malformed,burn,extra].all (fun x => x.exit == .reverted [] &&
      x.seen.map (fun o => (o.kind,o.frame.owner)) == [(.staticCall,target)]) &&
      malformed.seen.map (fun x => x.frame.gas - x.gasLeft) == [16] &&
      low.exit == .exception && extra.gas + high < high * 3 do return false
  if lookup then
    -- A full but dirty address is rejected before any continuation.
    let some dirty := runAt true (withTail (some (22,22)) 0) [96,1,96,160,27,95,82,96,32,95,243] | return false
    return dirty.exit == .reverted [] && dirty.seen.map (fun o => o.frame.gas - o.gasLeft) == [22] &&
      ok.exit == .reverted [] && ok.seen.length == 1
  return ok.seen.map (fun o => o.frame.owner) == [500,400,400,500] &&
    ok.exit == .returned (EVM.write 32 1)
#guard consistent true
#guard consistent false
end FormalEVM.TestRouteSettlement
"""


def exercise(source, plan, code, at, changed):
    base, marker, _ = route.exercise(plan, code, at, changed).partition("def settle (")
    warm = "warm := fun _ => true, warmSlot := fun _ _ => true"
    assert marker and base.count(warm) == 1
    base = base.replace(warm, warm.replace("true", "false"))
    return f"""import {MODULE}
{route.certificate(source, plan, code, at)}
{base}
#guard ServiceFind.check code {at['reject']} {at['find']} {at['factoryGas']} {at['routeInput']} {at['routeOutput']}

def setup (lookup : Bool) (test : EVM.Bytes) : EVM.Frame × EVM.Bytes × EVM.Bytes :=
  if lookup then (⟨{at['find']},[700,{at['routeOutput']},600],[]⟩,test,[])
  else (⟨{at['routeOutputPricing']},[500,600],[]⟩,reply 1,test)

def model (lookup : Bool) (j : State) (p : Process) :=
  if lookup then
    ServiceFind.search j p {at['factoryGas']} 400 700 {at['routeOutput']} [600] (fun q _ => eval j q)
  else
    ServiceRoutePrice.output j p {at['query']} {at['reject']} {at['priceExit']} {at['peerQuote']}
      settlements 400 500 600 (fun q _ _ => eval j q)
{CHECKS}"""


def main():
    replay.lake_build.build(MODULE, route.PRICING, route.routes.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    sources = [source, route.variant(source)]
    positions = set()
    for changed, (text, plan) in enumerate(zip(sources, replay.market.trade_plans(sources), strict=True)):
        code, at, _ = replay.market.link_runtime(plan)
        positions.add(at["peerQuote"])
        try:
            report = replay.check(exercise(text, plan, code, at, bool(changed)))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        replay.audit(report)
    assert len(positions) == len(sources)
    print("Cold static factory and peer reads match the interpreter in both layouts")


if __name__ == "__main__":
    main()
