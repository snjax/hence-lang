"""Certify both LP selectors from run through settlement on relocated images."""
import json
import re
import subprocess

import market_find
import market_liquidity_entry
import market_liquidity_logs
import market_liquidity_pay
import market_proportion
import market_quotes
import market_replay as replay
import market_seed
from test_market_more_issue import source_claim

MODULE = "FormalEVM.IR.Auto.ServiceLiquidityHistory"


def exercise(plan, at, strict_add):
    add, burn = (plan["liquidity"][key] for key in ("issue", "burn"))
    entries = replay.market.entries(plan)
    issue, withdraw = (entries[row["name"]][0] for row in (add, burn))
    layout = f"""raw code plan targets {at['receive']} gates readers
    {market_seed.site(at)} {at['query']} {market_proportion.site(at, True)} {market_proportion.site(at, False)}
    {at['addPriced']} {at['removePriced']} {at['refundShares']} {at['perform']} {at['transferGas']} {at['removed']}
    {replay.bounds(add)} {replay.bounds(burn)} {json.dumps(add['name'])} {json.dumps(burn['name'])}"""
    return f"""section
open World World.Execution IR.Auto

theorem parsed : {source_claim(plan)} := by native_decide

theorem charge : ServiceCharge.Certificate code (IR.GatedBucket.rejectPC plan)
    {at['collect']} {at['perform']} {at['transferGas']} where
  collector := by native_decide
  shared := ServicePayout.shared (by native_decide) factoryLookup.gate

theorem liquidityPay : {market_liquidity_pay.claim(at)} where
  logs := liquidityLogs
  shared := charge.shared
  checked := by native_decide

def Settlements : Prop :=
  ServiceLPResult.Settlements raw DSL.Exchange.Full.imports code
    {at['perform']} {at['transferGas']} {at['issued']} {at['removed']}

theorem settlements : Settlements := ServiceLPResult.certify charge.shared liquidityLogs

def Priced (c : ServiceLiquidityEntry.Costs) : Prop :=
  ServiceMoreIssue.ExecutionAt raw code {replay.bounds(add)} {at['query']} reject
    {market_proportion.site(at, True)} {at['addPriced']} {at['collect']} {at['issued']} {at['perform']} {at['transferGas']}
    c.addGuard c.overflow (some c.addWrite) ∧
  ServiceRedemption.ExecutionAt raw code {replay.bounds(burn)} {at['query']} reject
    {market_proportion.site(at, False)} {at['removePriced']} {at['refundShares']} {at['perform']} {at['transferGas']} {at['removed']}
    c.removeGuard c.owner c.funds (some c.removeWrite)

theorem priced : Priced lpCosts :=
  ⟨ServiceMoreIssue.certifyAt lpPrice added addGuard addFits charge liquidityLogs,
    ServiceRedemption.certifyAt lpPrice removed removeGuard removeOwner removeFunds
      (by native_decide) liquidityPay⟩

def Closed : Prop :=
  ServiceLiquidityEntry.Execution {layout}

theorem closed : Closed :=
  liquidityEntry.resolution.execute parsed seed charge liquidityLogs
    priced.1.forget priced.2.forget

def History : Prop := ServiceLiquidityEntry.History {layout}

theorem history : History :=
  ServiceLiquidityEntry.Execution.history closed settlements lpPrice

-- Every probe starts with calldata at PC 0. The token returns a configurable
-- balanceOf word and either true or false for the final payment.
def probe (seed burn : Bool) (budget : Nat) (warm : Bool) (pay := true) (edge := false)
    (ro := false) (busy := false) (reserve : UInt8 := 13) (short := false) :=
  let token : EVM.Bytes := [54,96,36,20,96,reserve-1,2,96,1,1,95,82,96,if short then 31 else 32,95,243]
  let shares := if seed then 0 else 13
  let value := if seed then 1000000000 else if burn then 0 else 7
  let data := if burn then EVM.write 4 {withdraw} ++ [7,if edge then 7 else 6,1,1].flatMap (EVM.write 32)
              else EVM.write 4 {issue} ++ [1,if edge then 8 else 9,1].flatMap (EVM.write 32)
  let j : State :=
    {{ledger := {{state := {{
                  transient := fun _ k => if busy && k == 0 then 2 else 0,
                  current := fun _ k => if k == 0 then 400 else if k == 1 || k == LP.units 100 then shares
                    else if k == Exchange.factorySlot then 300 else 0}},
                balance := fun a => if a == 200 then value + shares else 5,
                code := fun a => if a == 200 then code else if a == 300 then [96,200,95,82,96,32,95,243]
                  else if a != 400 then [] else if pay then token else (token.set 5 13).set 8 0}},
     warm := fun _ => warm, warmSlot := fun _ _ => warm}}
  (World.Execution.run j ⟨200,200,100,value,data,budget,ro⟩).map fun o =>
    (o.exit,o.gasLeft,o.observed.map fun t => (t.frame.codeAt.val,t.frame.readOnly),
      o.pending.ledger.state.transient 200 0, o.pending.ledger.state.current 200 1,
      o.pending.ledger.state.current 200 (LP.units 100),o.pending.ledger.state.logs)

def expected (seed burn : Bool) (tokens : Nat) :=
  let units := if seed then 1000000000 else 7
  let args := [100, if burn then 7 else units, tokens]
  let shares := if burn then [100,0,units] else [0,100,units]
  let event := if burn then "RemoveLiquidity" else "AddLiquidity"
  [encodeLog 200 ⟨ServiceCompletion.event raw DSL.Exchange.Full.imports event,args⟩,
   encodeLog 200 ⟨ServiceLiquidityLogs.transfer,shares⟩]

def executionOK : Bool :=
  [(true,false),(false,false),(false,true)].all fun (seed,burn) =>
  [true,false].all fun warm => Id.run do
    let prior := if seed then 0 else 13
    let post := if seed then 1000000000 else if burn then 6 else 20
    let data := if seed then EVM.write 32 post else if burn then EVM.write 32 7 ++ EVM.write 32 7
      else EVM.write 32 7
    let calls := [(if seed then 300 else 400,true)] ++
      (if burn then [(100,false)] else []) ++ [(400,false)]
    let some (.returned ret,left,seen,0,a,b,logs) := probe seed burn 150000 warm | return false
    let some (.reverted [],_,failed,0,x,y,[]) := probe seed burn 150000 warm false | return false
    let some (.exception,0,[],0,_,_,[]) := probe seed burn 150000 warm (ro:=true) | return false
    let some (.reverted [],0,[],2,_,_,[]) := probe seed burn 120 warm (busy:=true) | return false
    let fee := 150000-left
    let some (.exception,0,_,0,r,s,[]) := probe seed burn (fee-1) warm | return false
    let some (.returned _,0,_,0,_,_,again) := probe seed burn fee warm | return false
    let some (edge,_,trace,_,_,_,_) := probe seed burn 150000 warm (edge:=true) | return false
    let refused := !seed && burn != {str(strict_add).lower()}
    if !seed then
      -- Same input and supply, but a new answer changes both the token
      -- amount in the event and the second return word of a redemption.
      let some (.returned changed,_,visits,0,_,_,events) :=
        probe seed burn 150000 warm (reserve:=11) | return false
      let words := EVM.write 32 7 ++ (if burn then EVM.write 32 5 else [])
      if changed != words || visits != calls || events != expected seed burn (if burn then 5 else 6) then
        return false
      -- An incomplete answer stops before either send or any committed log.
      let some (.reverted [],_,[(400,true)],0,u,v,[]) :=
        probe seed burn 150000 warm (short:=true) | return false
      if u != prior || v != prior then return false
    return logs == expected seed burn (if seed then 9 else if burn then 7 else 8) && again == logs && seen == calls && failed == calls && ret == data && a == post && b == post &&
      x == prior && y == prior && r == prior && s == prior &&
      (if refused then edge == Exit.reverted [] && trace == [(400,true)]
       else edge == Exit.returned data && trace == calls)

theorem checkedExecution : executionOK = true := by native_decide
end
end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : Priced lpCosts ∧ Closed ∧ Settlements ∧ History ∧ executionOK = true :=
  ⟨priced,closed,settlements,history,checkedExecution⟩
end FormalEVM.Request
"""


def check(source, plan, code, at, strict_add):
    costs = {}
    fragments = [*replay.fragments(code, at, plan["liquidity"]["issue"], "add", costs=costs),
                 *replay.fragments(code, at, plan["liquidity"]["burn"], "remove", costs=costs)]
    header = replay.prelude(source, plan, code, at)
    parts = [f"import {MODULE}", header,
             replay.admission(plan, at), replay.decoding(plan, code, at),
             market_liquidity_entry.generate(plan, code, at, replay.OPS),
             market_quotes.generate(plan, code, at),
             market_proportion.generate(plan, code, at, replay.OPS, replay.entry_steps),
             market_find.generate(plan, code, at), market_seed.generate(plan, code, at),
             market_liquidity_logs.generate(plan, code, at),
             *fragments, replay.liquidity_prices(costs),
             exercise(plan, at, strict_add)]
    text = replay.auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as error:
        raise AssertionError(error.stdout + error.stderr) from error
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"parsed", "lpSource", "pairKernel", "seed", "charge", "liquidityPay",
            "checkedExecution"} <= names, names
    if strict_add:
        # Keep the same valid bytecode, reduce each write allowance by one
        # in the storage proof itself. Both calls must fail at their own cap.
        trial = "\n".join([header, *fragments, "end FormalEVM.Candidate"])
        for side in ("addWrite", "removeWrite"):
            cap = costs[side]
            old = f"reject (some {cap}) := by"
            assert old in trial
            trial = trial.replace(old, f"reject (some {cap-1}) := by", 1)
        try:
            replay.check(trial)
        except subprocess.CalledProcessError as err:
            output = err.stdout + err.stderr
            errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
            rejected = [trial.splitlines()[int(n)-1].split()[0] for n, msg in errors
                        if "omega could not prove" in msg]
            assert sorted(rejected) == ["replay_add", "replay_remove"] and len(errors) == 2, output
        else:
            raise AssertionError("underpriced storage paths accepted")
    return costs


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    base = replay.DEFAULT.read_text()
    sources = [
        base.replace("addLiquidity", "contribute")
            .replace("amount <= maxTokens", "amount < maxTokens && amount <= maxTokens"),
        base.replace("removeLiquidity", "redeem")
            .replace("eth >= minEth && tokens", "eth > minEth && eth >= minEth && tokens")
            .replace("event RemoveLiquidity(indexed address, indexed Nat, indexed Nat)",
                     "event RemoveLiquidity(address, Nat, Nat)"),
    ]
    assert "amount < maxTokens" in sources[0] and "eth > minEth" in sources[1]
    prices = []
    positions = set()
    for source, plan in zip(sources, replay.market.trade_plans(sources), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        positions.add(tuple(at[key] for key in market_liquidity_entry.LOCKS))
        prices.append(check(source, plan, code, at, source == sources[0]))
    assert len(positions) == 2
    add, burn = prices
    for side in ("add", "remove"):
        delta = add[side + "Guard"] - burn[side + "Guard"]
        assert delta != 0 and add[side + "Write"] - burn[side + "Write"] == delta
    assert all(add[key] == burn[key] for key in ("overflow", "owner", "funds"))
    print("LP run and storage limits verified on two altered layouts, both underpriced writes rejected")


if __name__ == "__main__":
    main()
