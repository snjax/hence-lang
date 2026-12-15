"""Compare payment continuations with the actual rebuilt image and every visible effect."""
import json
import subprocess

import market_replay as replay

MODULE = "FormalEVM.IR.Auto.ServiceReceipt"


def exercise(source, code, at):
    return f"""import {MODULE}
namespace FormalEVM.TestReceipts
open World World.Execution IR.Auto

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def raw := {json.dumps(source, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat
def code : EVM.Bytes := {list(code)}
def deps := DSL.Exchange.Full.imports
def sale := ServiceCompletion.event raw deps "TokenPurchase"
def added := ServiceCompletion.event raw deps "AddLiquidity"
#guard ServiceCompletion.check raw deps code {at['tokenPaid']} {at['ethPaid']} {at['done']} {at['reply']}
#guard ServiceLiquidityLogs.check raw deps code {at['issued']} {at['removed']} {at['done']} {at['reply']}
#guard ServiceCollect.check code {at['collect']} {at['perform']}
#guard ServicePayout.check code {at['reject']} {at['perform']} {at['transferGas']}

inductive Step where
  | receiveEth | purchase | refund | issue
  deriving DecidableEq, Repr

def probe (machine : Bool) (step : Step) (caller asset : EVM.Bytes) (gas : Nat) :=
  let j : State :=
    {{ledger := {{state := {{current := fun _ _ => 400}}, balance := fun _ => 20,
                code := fun a => if a = 400 then asset else if a = 100 then caller else code}}
     warm := fun _ => true, warmSlot := fun _ _ => true}}
  let (pc,stack) := match step with
    | .receiveEth => ({at['payToken']},[9,7,9,100])
    | .purchase => ({at['payToken']},[9,7,9,600])
    | .refund => ({at['refundExcess']},[0,100,2,0,0,0,0,5,600])
    | .issue => ({at['collect']},[9,{at['issued']},9,13,77])
  let data := if step = Step.receiveEth then [] else EVM.write 4 123 ++ EVM.write 32 9
  let p : Process :=
    {{env := ⟨200,200,100,7,data,gas,false⟩,
     journal := writeTransient j 200 0 1, cpu := ⟨pc,stack,List.replicate 64 0⟩}}
  let actual : Option Outcome := if machine then eval j p else match step with
    | .refund => ServiceReceipt.refundResult raw deps code j p 400 600
        {at['payToken']} {at['perform']} {at['transferGas']} {at['tokenPaid']} 5
    | .issue => ServiceCharge.outcome j p {at['perform']} {at['transferGas']} {at['issued']} 9 400
        [9,13,77] (ServiceLiquidityLogs.issueResult raw deps code {at['issued']} 9 13 j)
    | _ => ServiceReceipt.tokenResult raw deps code j p 400 (if step = Step.receiveEth then 100 else 600)
        {at['perform']} {at['transferGas']} {at['tokenPaid']} 9 7 9
  actual.map fun (o : Outcome) => (o.exit, o.gasLeft, o.observed, o.pending.ledger.state.transient 200 0,
    o.pending.ledger.balance 100, o.pending.ledger.state.logs)

def yes : EVM.Bytes := [96,1,95,82,96,32,95,243]
def denied : EVM.Bytes := [95,95,253]
def verify (step : Step) : Bool :=
  let cases : List (EVM.Bytes × EVM.Bytes) :=
    [([0],yes), ([0],yes.set 1 0), ([0],yes.set 5 31), ([0],denied),
     (denied,[0x41]), ([0],[0x41]), ([0x41],yes)]
  let same := cases.all fun (caller,token) =>
    [0,50,51,69,70,2000,9099,9100,20000].all fun g =>
      probe true step caller token g == probe false step caller token g
  let logs := if step = Step.issue then
      [encodeLog 200 ⟨added,[100,7,9]⟩,encodeLog 200 ⟨ServiceLiquidityLogs.transfer,[0,100,13]⟩]
    else [encodeLog 200 ⟨sale,[100,if step = Step.refund then 5 else 7,9]⟩]
  let expected := if step = Step.receiveEth then [] else EVM.write 32 (if step = Step.issue then 13 else if step = Step.refund then 5 else 9)
  same && match probe false step [0] yes 20000, probe false step [0] denied 20000 with
    | some (.returned bytes,_,seen,0,balance,ls), some (.reverted [],_,_,0,20,[]) =>
      bytes == expected && ls == logs && balance == (if step = Step.refund then 22 else 20) &&
      seen.map (fun (o : Observation) => o.frame.owner.val) == (if step = Step.refund then [100,400] else [400])
    | _,_ => false

#guard verify .receiveEth
#guard verify .purchase
#guard verify .refund
#guard verify .issue
end FormalEVM.TestReceipts
"""


def main():
    replay.lake_build.build(MODULE)
    source = replay.DEFAULT.read_text()
    variant = source.replace("TokenPurchase(indexed address, indexed Nat, indexed Nat)",
                             "TokenPurchase(address, Nat, Nat)").replace("addLiquidity", "fund")
    plans = replay.market.trade_plans([source, variant])
    layouts = [replay.market.link_runtime(plan) for plan in plans]
    assert layouts[0][1]["issued"] != layouts[1][1]["issued"]
    for text, (code, at, _) in zip((source, variant), layouts):
        try:
            replay.check(exercise(text, code, at))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
    print("Checked receive, payout, refund and issuance against 504 executions on two DSL layouts")


if __name__ == "__main__":
    main()
