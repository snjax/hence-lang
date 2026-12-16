"""Check routed payment funding against the interpreter for cold calls and aliased addresses."""
import subprocess

import market_replay as replay
import test_market_route_settlement as route

MODULE = "FormalEVM.IR.Auto.ServicePeerGas"


CHECKS = """
open ServicePeerGas
#check ServicePeerGas.funded
#check ServicePeerGas.policy_bounded

-- The test peer and the token each execute reply, which spends 16.
def priced : ServiceQuotes.ChildBudget := some (16,16)
def limits : ServiceSwapGas.Limits := ⟨priced,priced⟩
#guard (policy limits none).query.isNone && (policy limits none).transfer == priced
#guard (policy limits priced).query == priced && (policy limits priced).transfer == priced

def runAt (r : Hop) (price quote fee gas : Nat) (asset target : EVM.Bytes)
    (which : Address := 500) : Option Result := do
  let stack := ServiceRouteSettlement.stack r.exact price quote which 600
  let cpu : EVM.Frame := ⟨(settlements r.exact).price,stack,List.replicate 64 42⟩
  let got ← simulate gas cpu asset target eval
  let model := simulate gas cpu asset target fun j p =>
    atSite j p r price quote fee which
  guard (model == some got)
  return got

def consistent (r : Hop) (price quote fee : Nat) : Bool := Id.run do
  let g := fee + budget limits priced suffix
  let high := fee + budget limits none suffix
  let some ok := runAt r price quote fee g (reply 1) (reply 9) | return false
  let some same := runAt r price quote fee g (reply 1) [] 400 | return false
  let some bad := runAt r price quote fee g (reply 1) ((reply 9).set 5 31) | return false
  let some fail := runAt r price quote fee g (reply 0) (reply 9) | return false
  -- A peer consuming its whole grant leaves enough for the parent's REVERT.
  -- With a larger supplied budget, actual spend can exceed the threshold.
  let some burn := runAt r price quote fee high (reply 1) [95,86] | return false
  let some extra := runAt r price quote fee (high * 3) (reply 1) [95,86] | return false
  let some low := runAt r price quote fee 1 (reply 1) (reply 9) | return false
  let answer := if r.exact == .input then 9 else price
  let aliased := if r.exact == .input then 1 else price
  let costs := fun (x : Result) => x.seen.map fun y => y.frame.gas - y.gasLeft
  return ok.exit == .returned (EVM.write 32 answer) && ok.lock == 0 && ok.logs.length == 1 &&
    same.exit == .returned (EVM.write 32 aliased) && same.lock == 0 &&
    same.seen.map (fun x => x.frame.owner) == [400,400] &&
    costs ok == [16,16] && costs same == [16,16] &&
    bad.seen.length == 2 && fail.seen.length == 1 &&
    [bad,fail,burn,extra].all (fun x => x.exit == .reverted [] && x.logs.isEmpty) &&
    extra.gas + high < high * 3 && low.exit == .exception
"""


def exercise(source, plan, code, at, changed):
    # Reuse the same generated definitions, byte checks and evaluator as
    # the unrestricted routed execution test, switching both accesses to cold.
    base, marker, _ = route.exercise(plan, code, at, changed).partition("def settle (")
    warm = "warm := fun _ => true, warmSlot := fun _ _ => true"
    assert marker and base.count(warm) == 1
    base = base.replace(warm, warm.replace("true", "false"))

    def side(name):
        index = next(i for i, r in enumerate(plan["routes"]) if r["path"] == name and r["lookup"])
        label = "riPrice" if name == "Input" else "roPrice"
        return f"hop{index}", route.schedule(code, at[label])[0]

    ri, gi = side("Input")
    ro, go = side("Output")
    return f"""import {MODULE}
{route.certificate(source, plan, code, at)}
{base}
def suffix := ServiceSwapGas.ethTail raw DSL.Exchange.Full.imports code {at['ethPaid']}
def atSite (j : State) (p : Process) (r : Hop) (price quote fee : Nat) (peer : Address) :=
  ServiceRouteSettlement.outcome raw DSL.Exchange.Full.imports code settlements
    {at['collect']} {at['perform']} {at['transferGas']} {at['ethPaid']} {at['peerInput']} {at['peerOutput']}
    j p r price quote 400 peer 600 fee
{CHECKS}
#guard consistent {ri} 3 0 {gi}
#guard consistent {ro} 6 2 {go}
-- A zero-value CALL to the peer can also be a CALL 0 to the token.
#guard consistent {ro} 6 0 {go}
#eval IO.println s!"Peer gas {{[({gi} + budget limits priced suffix, {go} + budget limits priced suffix),
    ({gi} + budget limits none suffix, {go} + budget limits none suffix)]}}"
end FormalEVM.TestRouteSettlement
"""


def main():
    replay.lake_build.build(MODULE, route.PRICING, route.routes.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    sources = [source, route.variant(source)]
    positions, prices = set(), set()
    for changed, (text, plan) in enumerate(zip(sources, replay.market.trade_plans(sources), strict=True)):
        code, at, _ = replay.market.link_runtime(plan)
        positions.add(at["roPrice"])
        try:
            report = replay.check(exercise(text, plan, code, at, bool(changed)))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        replay.audit(report)
        row, = (s for s in report.stdout.splitlines() if s.startswith("Peer gas"))
        prices.add(row)
        print(row)
    assert len(positions) == len(prices) == len(sources)


if __name__ == "__main__":
    main()
