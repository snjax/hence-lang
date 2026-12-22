"""Check upfront reservation and actual ETH settlement on the ThreePool access-list trace.

Keep every deployment, input, limit and access list. Assign two extra senders
to caller-independent views, vary gas prices and fund each payer separately.
"""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import gas_meter
import journal_budget
import lake_build
from fixed_project_replay import gas_column
from verify_three_pool import ROOT, scenario

ARCHIVE = ROOT / "bench/results/three_pool/access"
IMPORTS = ("Hence.IR.Auto.Batch.ProjectInputs", "Hence.IR.Auto.Batch.JournalInputAudit", "Hence.IR.Auto.ErrorABI",
           "Hence.ThreePool.Code", "Hence.CurveLP.Text", "Hence.CurveLP.Headers",
           "Hence.CurveLP.Code", "Hence.CurveLP.Replay", "Hence.Token.Image")
IMAGES = "(ThreePool.init,ThreePool.code),(Token.init,Token.code),(CurveLP.init,CurveLP.code)"
VIEWS = {"get_dy", "get_dy_underlying", "get_virtual_price", "calc_token_amount",
         "coins", "balances", "owner", "admin_balances", "future_A", "admin_fee", "fee"}


def workload():
    rows = [json.loads(line) for line in (ARCHIVE / "history.jsonl").read_text().splitlines()]
    gas = gas_column((ARCHIVE / "gas.tsv").read_bytes(), "ThreePool", len(rows))
    funds, bills = Counter(), Counter()
    deployments, requests = [], []
    for i, (r, used) in enumerate(zip(rows, gas, strict=True)):
        item = {k: r[k] for k in ("from", "to", "input", "timestamp", "accessList") if k in r}
        if r["type"] == "CREATE":
            deployments.append(dict(item, role=r["role"], gasLimit=r["gasLimit"]))
            continue
        if r["method"] in VIEWS:
            item["from"] = f"0x{0xa000 + i % 2:040x}"
        price = 1 + i % 5
        overhead = gas_meter.intrinsic(bytes.fromhex(r["input"][2:]))
        overhead += gas_meter.access_fee(gas_meter.access_list(r.get("accessList", [])))
        requests.append(dict(item, frameGas=r["gasLimit"] - overhead, gasPrice=price, value=r["value"], keep=True))
        funds[item["from"]] += price * r["gasLimit"] + r["value"]
        bills[item["from"]] += price * used
    assert (len(deployments), len(requests), len(funds)) == (5, 59, 3)
    return dict(deployments=deployments, balances=funds, requests=requests), bills, rows[5:]


def render(path):
    data, bills, calls = workload()
    path.write_text(json.dumps(data))
    history, (terms, _, _) = scenario(None, path)
    trace, _ = history.definition("trace", IMAGES)
    books = [f"⟨{d['to']},{d['from']}⟩" for d in data["deployments"] if d["role"].startswith("coin")]
    expected = ", ".join(str(r["ok"]).lower() for r in calls)
    children = sum(len(r["children"]) for r in calls)
    first = data["requests"][0]
    assert calls[0]["method"] == "set_minter"
    reserve = calls[0]["gasLimit"] * first["gasPrice"] + first["value"]
    imports = "\n".join(f"import {module}" for module in IMPORTS)
    return f"""{imports}
namespace Hence.Tests.PaidPool
open World World.Execution IR.Auto IR.Auto.Batch IR.Auto.Batch.JournalReplay
{trace}
def lp : Address := {history.workload.addresses['lp']}
def books : List ProjectReplay.Book := [{', '.join(books)}]
def model := CurveLP.Replay.model 2 trace "Curve.fi DAI/USDC/USDT".toUTF8.toList "3Crv".toUTF8.toList 18 0
def roots : List ProjectReplay.Root := ⟨lp,CurveLP.code,some (LeafReplay.tags model)⟩ ::
  books.map (fun b => ⟨b.token,Token.code,none⟩)
def xs := ([{', '.join(terms)}] : List (Option ServiceReplay.Request)).filterMap id
def bills : ProjectReplay.Funds := [{', '.join(f'({a},{v})' for a, v in bills.items())}]
{journal_budget.DIAGNOSIS}
def test : IO Unit := do
  let some a := deploy [{IMAGES}] trace roots | throw <| IO.userError "deployment failed"
  let who := Participants.derive lp books xs
  let admit := fun d => Participants.admit d who lp books CurveLP.textSource.key (CurveLP.Accepts .set_name) xs
  let audit := fun d => Participants.inputCheck (some d) lp books CurveLP.textSource.key
    (CurveLP.Accepts .set_name) (Dynamic.fields DSL.CurveLP.rename.params) (CurveLP.price .set_name + 214)
  unless xs.length == {len(calls)} && Participants.ready who books && admit a && audit a xs do
    throw <| IO.userError "paid history rejected"
  let ordinary := fun d => Participants.admitDecoded (Dynamic.fields DSL.CurveLP.rename.params)
    (CurveLP.price .set_name + 214) d who lp books (CurveLP.Accepts .set_name)
  -- Keep all paid requests except the initial handoff. The following
  -- calls may now revert but must still yield a receipt per request.
  let rest := xs.drop 1
  -- A discarded dynamic writer is admissible only after handoff.
  let writer := JournalReplay.call 0xabcd lp
    (EVM.write 4 0xe1430e06 ++ [64,96,0,0].flatMap (EVM.write 32)) 90000 1700000800 false
  if !audit a (xs ++ [writer]) || audit a (writer :: xs) then
    throw <| IO.userError "writer admitted outside handoff policy"
  if !ordinary a xs || !ordinary a rest || !audit a rest ||
      Participants.admit a who lp books CurveLP.textSource.key (CurveLP.Accepts .set_name) rest then
    throw <| IO.userError "wrong input scope"
  let j := a.entry
  -- The same checked domain also admits short and malformed calldata, DSL
  -- denials and calls that run out of gas. Probe both sides of the thresholds.
  let invoke := fun (sig : Nat) (args : List Nat) (gas : Nat) => JournalReplay.call 0xa000
    a.client.target (EVM.write 4 sig ++ args.flatMap (EVM.write 32)) gas 1700000801 true
  let owner := invoke 0x8da5cb5b []
  let badIndex := invoke 0x4903b0d1 [3]
  let denied := invoke 0xe3698853 []
  let edge := [owner 2323, owner 2324, badIndex 239, badIndex 240, denied 2448, denied 2449,
    denied 26790, invoke 0x6b441a40 [2^160] 50451, invoke 0x6b441a40 [] 50451, invoke 0xabcdeffe [] 50451]
  unless ordinary a edge do throw <| IO.userError "boundary cases not admitted"
  let some (steps,_) := ServiceReplay.driveJournal j edge | throw <| IO.userError "missing boundary outcome"
  let expected : List Exit := [.exception,.returned (EVM.write 32 {first["from"]}),.exception,.reverted [],
    .exception,.reverted [],.reverted [],.reverted [],.reverted [],.reverted []]
  unless steps.map (·.receipt.exit) == expected && steps.all (·.receipt.observed.isEmpty) &&
      steps.map (·.receipt.gasLeft) == [0,0,0,0,0,0,26790-2449,50451-237,50451-212,50451-160] do
    throw <| IO.userError "wrong boundary result, calls or gas"
  -- The first five paid transactions hand off the LP role, approve all coins
  -- and seed the pool. Test two client denials after a successful child call
  -- on a fork of this prefix, preserving the original paid history.
  let some (_,k) := ServiceReplay.driveJournal j (xs.take 5)
    | throw <| IO.userError "no prior deposits"
  let user : Address := {first["from"]}
  let probe := fun (target : Address) sig (args : List Nat) gas => JournalReplay.call user target
    (EVM.write 4 sig ++ args.flatMap (EVM.write 32)) gas 1700000801 true
  let some coin := books[1]? | throw <| IO.userError "missing token"
  let balance := probe coin.token 0x70a08231 [user.val] 50000
  let trade := probe a.client.target 0x3df02124 [1,2,9000000000,2^256-1] 427147
  let single := probe a.client.target 0x1a4d01d2 [10^18,0,2^256-1] 637934
  let some ([before,failed,after,exit],_) := ServiceReplay.driveJournal k [balance,trade,balance,single]
    | throw <| IO.userError "missing rejection after paid prefix"
  unless before.receipt.exit.success && before.receipt.exit == after.receipt.exit &&
      failed.receipt.observed.map (·.exit.success) == [true] &&
      failed.receipt.exit == .reverted (DSL.Fixed.Reason.text "Exchange resulted in fewer coins than expected").encode &&
      exit.receipt.observed.map (·.exit.success) == [true] &&
      exit.receipt.exit == .reverted (DSL.Fixed.Reason.text "Not enough coins removed").encode do
    throw <| IO.userError "revert mismatch"
  -- The second actor has no approvals or LP shares. Coin refusals carry
  -- typed errors, LP refusals are empty. The parent rejects both with empty
  -- data, including a burn refused after three successful transfers.
  let checkCoin := probe coin.token 0x70a08231 [0xa000] 50000
  let blocked := [invoke 0x3df02124 [1,2,9000000000,0] 427147,
    invoke 0xecb586a5 [10^18,0,0,0] 488022,
    invoke 0x9fdaea0c [10^18,0,0,10^20] 1035415,
    invoke 0x1a4d01d2 [10^18,0,0] 637934, invoke 0x4515cef3 [10^18,0,0,0] 2791432]
  let fork := checkCoin :: blocked ++ [checkCoin]
  unless ordinary a (xs.take 5 ++ fork) do throw <| IO.userError "peer refusals not admitted"
  let some ([b,swap,rm,imbalance,one,add,e],_) := ServiceReplay.driveJournal k fork
    | throw <| IO.userError "missing peer refusal"
  let failed := [swap,rm,imbalance,one,add]
  let label := fun (x : Exit) => match x with
    | .returned ys => some (true,ys.length)
    | .reverted ys => some (false,ys.length)
    | _ => none
  let word := some (true,32)
  let burn := some (false,0)
  let token := some (false,100)
  unless b.receipt.exit == .returned (EVM.write 32 0) && e.receipt.exit == b.receipt.exit &&
      failed.all (fun q => q.receipt.exit == .reverted [] && q.receipt.gasLeft > 0) &&
      failed.map (fun q => q.receipt.observed.map (label ·.exit)) ==
        [[token],[word,word,word,word,burn],[word,burn],[word,burn],[word,token]] do
    throw <| IO.userError "wrong child refusal, parent result or rollback"
  -- Removing the handoff releases its entire reserve for the first payer.
  -- Calculate that amount from the recorded transaction limit independently.
  let available := fun x => j.ledger.balance x - if x == {first["from"]} then {reserve} else 0
  let reduced : State := {{j with ledger := {{j.ledger with balance := available}}}}
  unless ordinary {{a with entry := reduced}} rest do throw <| IO.userError "exact reserve rejected"
  let some (unlinked,other) := ServiceReplay.driveJournal reduced rest | throw <| IO.userError "ordinary history stopped"
  if unlinked.length != rest.length then throw <| IO.userError "missing receipt"
  for (start,requests) in [(j,xs),(reduced,rest)] do
    unless (reserveGap start requests).isNone do throw <| IO.userError "false reserve gap"
    for (sender,_) in bills do
      let balance := fun x => start.ledger.balance x - if x == sender then 1 else 0
      let short : State := {{start with ledger := {{start.ledger with balance}}}}
      let some [index,who,haveWei,need] := reserveGap short requests
        | throw <| IO.userError "no reserve diagnostic"
      unless (requests[index]?.map (·.frame.sender)) == some sender &&
          (requests.drop (index + 1)).all (·.frame.sender != sender) && who == sender.val &&
          haveWei + 1 == need && need == start.ledger.balance sender do
        throw <| IO.userError "wrong reserve gap"
      if ServiceReplay.Budget.check short requests || ordinary {{a with entry := short}} requests ||
          audit {{a with entry := short}} requests then
        throw <| IO.userError "underfunded payer admitted"
  let some (qs,k) := ServiceReplay.driveJournal j xs | throw <| IO.userError "execution failed"
  let exits := qs.map (fun q => q.receipt.exit.success)
  let nested := qs.foldl (fun m q => m + q.receipt.observed.length) 0
  unless exits == [{expected}] && nested == {children} do throw <| IO.userError "trace mismatch"
  for (sender,n) in bills do
    unless k.ledger.balance sender + n == j.ledger.balance sender do
      throw <| IO.userError "settled fee mismatch"
  -- Split the extended history at the end of the selected run, reusing
  -- the actual journal. A spender seen only in a discarded call still
  -- has to be checked, even though no committed LP allowance uses it.
  let selected := Participants.infer lp books qs
  let approve := fun (spender : Nat) keep => JournalReplay.call 0xabcd lp
    (EVM.write 4 0x095ea7b3 ++ EVM.write 32 spender ++ EVM.write 32 7) 90000 1700000800 keep
  let owner := JournalReplay.call 0xabcd a.client.target (EVM.write 4 0x8da5cb5b) 2324 1700000801 true
  let extra := [approve 0xcafe true, approve 0xbeef false, owner, {{owner with frame := {{owner.frame with gas := 0}}}}]
  for (setup,d,base,past,last) in [(true,a,xs,qs,k), (false,{{a with entry := reduced}},rest,unlinked,other)] do
    let ys := base ++ extra
    let chosen := Participants.derive lp books ys
    let ordinary := fun users => Participants.admitDecoded (Dynamic.fields DSL.CurveLP.rename.params)
      (CurveLP.price .set_name + 214) d users lp books (CurveLP.Accepts .set_name) ys
    let locked := Participants.admit d chosen lp books CurveLP.textSource.key (CurveLP.Accepts .set_name) ys
    unless audit d ys && Participants.ready chosen books && ordinary chosen && locked == setup &&
        !ordinary (chosen.erase 0xbeef) do throw <| IO.userError "wrong extended input scope"
    let some (rs,endState) := ServiceReplay.driveJournal last extra | throw <| IO.userError "continuation stopped"
    unless rs.map (·.receipt.exit.success) == [true,true,true,false] &&
        endState.ledger.state.current lp (LP.limit 0xabcd 0xcafe) == 7 &&
        endState.ledger.state.current lp (LP.limit 0xabcd 0xbeef) == 0 &&
        !Participants.inBook selected lp books (past ++ rs) &&
        !Participants.inBook (chosen.erase 0xbeef) lp books (past ++ rs) &&
        Participants.inBook chosen lp books (past ++ rs) do throw <| IO.userError "wrong journal scope"
  IO.println s!"paid={{qs.length}} beforeSetup={{unlinked.length}} children={{nested}} payers={{bills.length}} charges={{bills.map Prod.snd}}"
#eval test
end Hence.Tests.PaidPool
"""


def main():
    with TemporaryDirectory() as work:
        test = Path(work) / "PaidPool.lean"
        test.write_text(render(Path(work) / "inputs.json"))
        lake_build.build(*IMPORTS)
        lake_build.run(ROOT, "env", "lean", "--trust=0", str(test), check=True)


if __name__ == "__main__":
    main()
