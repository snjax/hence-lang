"""Recheck LP guard and warm-slot paths on regenerated Market programs."""
import re
import subprocess

import market_liquidity_entry as lp
import market_replay as replay


def exercise(plan, changed):
    entries = replay.market.entries(plan)
    issue, remove = (plan["liquidity"][key]["name"] for key in ("issue", "burn"))
    add, burn = (entries[key][0] for key in (issue, remove))
    return f"""section
open World World.Execution
-- Keep the code and storage addresses different. The first child has empty
-- code, so its observation is retained even though the caller rolls back.
def probe (data : EVM.Bytes) (shares value : Nat) (gas := 50000) (warm := false)
    (busy := false) (ro := false) (factory : Nat := 300) :=
  let j : State :=
    {{ledger := {{state := {{
                  transient := fun a k => if busy && a == 250 && k == 0 then 2 else 0,
                  current := fun a k => if a != 250 then 0 else if k == 0 then 400 else
                    if k == 1 then shares else if k == Exchange.factorySlot then factory else 0}},
                balance := fun _ => value + 20,
                code := fun a => if a == 200 then code else []}},
     warmSlot := fun _ _ => warm}}
  (World.Execution.run j ⟨250,200,100,value,data,gas,ro⟩).map fun o =>
    (o.exit, o.gasLeft, o.observed.map fun t => (t.frame.codeAt.val,t.frame.readOnly))

-- Check both directions of the initial guard comparison independently
-- of the plan extractor. Preserve the first call when changing its guards.
def initialOK : Bool := Id.run do
  let .ok p := DSL.Service.parse raw DSL.Exchange.Full.imports | return false
  let some e := p.method "{issue}" | return false
  let .branch pre test yes (.finish xs result) := e.body | return false
  let guards := xs.takeWhile DSL.Service.Conjunction.plain
  let call :: rest := xs.dropWhile DSL.Service.Conjunction.plain | return false
  let matchesSource := fun actions =>
    let updated := {{e with body := .branch pre test yes (.finish actions result)}}
    let methods := p.methods.map fun m => if m.name == e.name then updated else m
    liquidityLayout.source {{p with methods}} "{issue}" "{remove}"
  let typed : DSL.Service.Action :=
    .rule ⟨[], .require (.ne (.scalar "token") (.addr 0)) (some ⟨"Denied",[],[]⟩)⟩ none
  return matchesSource xs && !(matchesSource (guards ++ typed :: call :: rest)) &&
    guards.all fun g =>
      let other := guards.filter (· != g)
      !(matchesSource (other ++ call :: rest)) &&
      !(matchesSource (other ++ call :: g :: rest)) &&
      !(matchesSource (guards ++ call :: g :: rest))

def entryOK : Bool := Id.run do
  -- Check both directions of the common guard set comparison. Preserve the
  -- required value guard so it cannot mask either stale schedule.
  let linked := fun l => IR.Auto.ServiceLiquidityEntry.linked raw DSL.Exchange.Full.imports l
    "{issue}" "{remove}"
  if linked {{liquidityLayout with common := [.value]}} ||
     linked {{liquidityLayout with common := .positive 2 :: liquidityLayout.common}} then return false
  let add := EVM.write 4 {add} ++ [1,2,1].flatMap (EVM.write 32)
  let burn := fun d => EVM.write 4 {burn} ++ [1,1,1,d].flatMap (EVM.write 32)
  let floor := {16 if changed else 1000000000}
  let some (.reverted [],cold,[]) := probe add 0 floor (factory:=0) | return false
  let some (.reverted [],hot,[]) := probe add 0 floor (warm:=true) (factory:=0) | return false
  let some (.reverted [],0,[]) := probe add 0 floor (50000-cold) (factory:=0) | return false
  let some (.exception,0,[]) := probe add 0 floor (50000-cold-1) (factory:=0) | return false
  let some (.reverted [],_,[]) := probe add 0 (floor-1) | return false
  let some (.reverted [],_,[]) := probe (burn 1) 0 0 | return false
  let some (.reverted [],_,[]) := probe (burn 1) 12 1 | return false
  let some (.reverted [],_,[]) := probe (add.take 99) 12 1 | return false
  let some (.reverted [],_,deadline) := probe (burn 0) 12 0 | return false
  let branches := [(add,0,floor,300), (add,12,1,400), (burn 1,12,0,400)]
  return initialOK && hot == cold+6000 && deadline == {('[(400,true)]' if changed else '[]')} &&
    branches.all fun (data,n,v,peer) => Id.run do
      let some (.reverted [],_,seen) := probe data n v | return false
      let some (.exception,0,[]) := probe data n v (ro:=true) | return false
      let some (.reverted [],0,[]) := probe data n v 120 (busy:=true) | return false
      let some (.exception,0,[]) := probe data n v 119 (busy:=true) | return false
      return seen == [(peer,true)]

theorem entryTest : entryOK = true := by native_decide
end
"""


def certificate(source, plan, code, labels, *, changed=None):
    goal = lp.claim(plan, labels, resolved=True)
    witness = "liquidityEntry.resolution"
    if changed is not None:
        goal += " ∧ entryOK = true"
        witness = f"⟨{witness},entryTest⟩"
    text = "\n".join([f"import {lp.RESOLUTION}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      lp.generate(plan, code, labels, replay.OPS, replay.entry_steps),
                      exercise(plan, changed) if changed is not None else "",
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {goal} := {witness}
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def variant(source):
    return (source.replace("addLiquidity", "contribute")
                  .replace("removeLiquidity", "redeem")
                  .replace("factory != zero && token != zero && msg.value >= 1000000000",
                           "msg.value > 15 && token != zero && factory != zero && msg.value > 15")
                  .replace("deadline > block.timestamp && minEth > 0 && minTokens > 0 && shares > 0",
                           "deadline >= block.timestamp && minEth > 0 && shares > 0"))


def main():
    replay.lake_build.build(lp.RESOLUTION, replay.MODULE, replay.ROUTER, replay.BOOT)
    base = replay.DEFAULT.read_text()
    altered = variant(base)
    original = "deadline > block.timestamp && maxTokens > 0 && msg.value > 0"
    shuffled = ("msg.value > 0 && maxTokens > 0 && deadline > block.timestamp && "
                "deadline > block.timestamp && maxTokens > 0")
    duplicate = base.replace(original, shuffled).replace(
        "factory != zero && token != zero && msg.value >= 1000000000",
        "token != zero && msg.value >= 1000000000 && token != zero && factory != zero && factory != zero")
    # Keep another strict and a non-strict time check in the body.
    extra = altered.replace(original, "minLiquidity >= block.timestamp && " + shuffled +
                            " && maxTokens > block.timestamp")
    sources = [base, duplicate, extra]
    sites = set()
    for source, plan in zip(sources, replay.market.trade_plans(sources), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        deadline, body = replay.market.liquidity_guards(plan["liquidity"])
        assert deadline == 2
        if source == extra:
            assert body == [("until", 0), ("value", 0), ("positive", 1), ("after", 1)]
        else:
            assert code.hex() == (replay.ROOT / "backend/market.runtime.hex").read_text().strip()
        sites.add(tuple(at[key] for key in lp.LOCKS))
        proof = certificate(source, plan, code, at, changed=source == extra)
        try:
            report = replay.audit(replay.check(proof))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"entryTest", "liquidityEntryPaths", "lpSource",
                "lpIssue_bytes", "lpBurn_bytes", "lpRegistered_bytes"} <= names, names
    assert len(sites) == 2

    # Decrease the published costs and both theorem statements together.
    # The rejection must come from byte costs even though the table agrees.
    prices = re.findall(r"reject d s\) (\d+) := by", proof)
    assert len(prices) == 2 and int(prices[0]) >= 6300 and int(prices[1]) >= 2100
    cheaper = proof
    for gas in prices:
        cheaper = cheaper.replace(f"reject d s) {gas} := by", f"reject d s) {int(gas)-1} := by")
    old_pair = f"{prices[0]}, {prices[1]}⟩"
    assert cheaper.count(old_pair) == 1
    cheaper = cheaper.replace(old_pair, f"{int(prices[0])-1}, {int(prices[1])-1}⟩")
    try:
        replay.check(cheaper)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        assert "timeout" not in output and "decide" in output, output
        failures = re.findall(r"Settlement\.lean:(\d+):\d+: error", output)
        lines = cheaper.splitlines()
        assert {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                for n in failures} == {"lpAddition", "lpRemoval"}, output
    else:
        raise AssertionError("accepted understated issue and burn gas")

    # Regenerate the proof from the mutated image so each byte fact still
    # holds. These contradictions must be caught by independent path, lock
    # and source obligations rather than a stale blob equality.
    bad = bytearray(code)
    supply = at["contribute.body"] + 1
    assert bad[supply] == 1
    bad[supply] = 2
    amount = bad.index(bytes.fromhex("600435"), at["redeem.body"], at["acquireRemove"]) + 1
    bad[amount] = 68
    lock = at["acquireAdd"] + 1
    assert bad[lock] == 1
    bad[lock] = 2
    mismatch = extra.replace("msg.value > 15", "msg.value > 16")
    proof = certificate(mismatch, plan, bytes(bad), at)
    try:
        replay.check(proof)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
        assert errors and not any("timeout" in msg for _, msg in errors), output
        lines = proof.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        assert failed == {"lpAddition", "lpRemoval", "lpSource", "liquidityEntryPaths"}, (failed, output)
    else:
        raise AssertionError("accepted an altered LP slot, argument, lock or minimum")
    print("Verified LP dispatch, reordered and repeated guards, cold/warm SLOADs and all "
          "three locks on three sources, rejecting stale schedules and four mutations")


if __name__ == "__main__":
    main()
