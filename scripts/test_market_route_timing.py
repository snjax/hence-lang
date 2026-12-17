"""Replay the pre-lock, post-lookup and post-kernel guards of all routed methods with gas."""
import re
import subprocess

import market_replay as replay
import market_routes as routes
from test_market_routes import rejected, split_limits, split_routes


# Execute the three non-contiguous regions independently in the EVM model.
# Valid calls must use exactly the reported gas. Malformed addresses,
# registry failures and bad prices must be rejected within that budget.
EXERCISE = """
namespace FormalEVM.TestRouteTiming
open Candidate World World.Execution IR.Auto.ServiceRoutes
set_option maxRecDepth 32000

def reaches (finish : Nat) (exact : Bool) : Nat → Process → Bool
  | 0, _ => false
  | fuel+1, p =>
    if p.cpu.pc == finish then !exact || p.env.gas == 0 else
    match step p with
    | .next q => reaches finish exact fuel q
    | _ => false

def exercise (r : Hop) : Bool :=
  let tag := IR.ServiceRoute.tag r.endpoint
  let price := prefixCost plan gates routeCosts r
  let shared := sharedCost routeCosts r
  let j : State := {ledger := {state := {}, code := fun _ => code}}
  let data := EVM.write 4 tag ++ [5,7,3,1000].flatMap (EVM.write 32) ++
    (if r.transfer then EVM.write 32 600 else [])
  let frame := fun a g => start j ⟨200,200,100,0,data ++ EVM.write 32 a,g,false⟩
  let before := fun a => {frame a price with cpu := ⟨5,[],[]⟩}
  let memory := if r.lookup then List.replicate 64 42 else []
  let after := fun a => {frame 400 shared with cpu := ⟨r.resume,[a,600],memory⟩}
  let limits := priceCost routePrices r
  let priced := fun x =>
    let xs := if r.exact == .input then [x,500,600] else [x,2,500,600]
    {frame 400 limits with cpu := ⟨(settlements r.exact).price,xs,memory⟩}
  reaches r.reader.finish true (price+1) (before 400) &&
    reaches reject false (price+1) (before (2^160)) &&
    reaches r.pricing true (shared+1) (after 500) &&
    reaches reject false (shared+1) (after 0) &&
    reaches collectPC true (limits+1) (priced 5) &&
    reaches reject false (limits+1) (priced (if r.exact == .input then 2 else 8))

#guard hops.all exercise
end FormalEVM.TestRouteTiming
"""


def certificate(source, plan, code, labels):
    proof = "\n".join([
        f"import {routes.TIMED}", replay.prelude(source, plan, code, labels),
        replay.admission(plan, labels), replay.decoding(plan, code, labels, timed_routes=True),
        routes.generate(plan, code, labels, replay.OPS, replay.entry_steps, timed=True),
        """end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate IR.Auto.ServiceRoutes
theorem delivered : """ + routes.claim(labels, execution=True) + """ ∧
    Priced code reject hops routeCosts ∧
    (∀ h ∈ hops, pricedAt h code reject """ + str(labels['collect']) + """ (settlements h.exact)
      (priceCost routePrices h)) ∧
    ∀ {p}, DSL.Service.Translation raw DSL.Exchange.Full.imports p → ∀ r ∈ hops,
      ∀ d : World.Execution.Snapshot, IR.Region.sig d.input = IR.ServiceRoute.tag r.endpoint →
        ∃ h ∈ gates, h.matchesSource p targets r.endpoint = true ∧ h.before = none ∧
          IR.Auto.ServiceReplay.TimedPath code d ⟨5,[],[]⟩ (h.accepts d = true ∧ r.valid d)
            r.reader.finish reject (r.stack d) (prefixCost plan gates routeCosts r) := by
  refine ⟨routed.execution,routeTiming,routeLimits,?_⟩
  intro p src r mem d hit
  exact timedPrefix routed src mem hit routeTiming
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(proof, "native", ("Candidate",))[0]


def accepted(proof, plan, split):
    try:
        result = replay.check(proof)
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    report = replay.audit(result)
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"routed", "peerTests0_block0", "peerTests1_block0", "decoding"} <= names
    abi = {r["name"]: i for i, r in enumerate(plan["surface"]["abi"])}
    assert {f"decode{abi[r['name']]}_block0" for r in plan["routes"]} <= names
    assert len(plan["routes"]) == 8
    if split:
        assert {f"hop{i}_select" for i in range(8)} <= names
    return len(re.findall(r"^theorem peerTests\d+ : timedShared", proof, flags=re.MULTILINE))


def main():
    replay.lake_build.build(routes.TIMED, replay.MODULE, replay.BOOT)
    original = replay.DEFAULT.read_text()
    lookup = "let target = findExchange(asset)"
    modified = split_limits(split_routes(original)).replace(lookup, "require asset != zero\n    " + lookup, 1)
    modified = modified.replace("tokenToTokenSwapInput", "hopIntoPool")
    # A real PUSH32 operand with embedded JUMPDEST must remain a single instruction.
    cap = (1 << 248) + 0x5b00
    guard = "require eth > minEth"
    assert modified.count(guard) == 1
    modified = modified.replace(guard, f"{guard} && eth < {cap + 1} && eth <= {cap + 8} && eth >= minEth")
    sources = [original, modified]
    counts = []
    for source, plan in zip(sources, replay.market.trade_plans(sources)):
        code, at, _ = replay.market.link_runtime(plan)
        proof = certificate(source, plan, code, at)
        exercise = EXERCISE.replace("collectPC", str(at["collect"]))
        counts.append(accepted(proof + exercise, plan, source == modified))
    assert counts == [2, 4]

    # Re-lift the mutated runtime so the byte checks are fresh. Only the comparison
    # with the source must fail, even though the stack effect and gas are identical.
    bad = bytearray(code)
    start = at["hopIntoPool.limits"]
    literal = b"\x7f" + cap.to_bytes(32, "big")
    pos = bad.index(literal, start, at["riCollected"])
    bad[pos + 32] ^= 1
    rejected(certificate(modified, plan, bytes(bad), at), {"routedLimit0"})

    # Alter only the price table, preserving the original traces and bytes.
    for path in (at["hopIntoPool.body"], at["routeInput"]):
        key = "def routeCosts : IR.Auto.ServiceTrades.GuardCosts := ["
        assert key in proof
        rejected(proof.replace(key, key + f"({path}, 0), "), {"routeTiming"})
    key = "def routePrices : IR.Auto.ServiceTrades.GuardCosts := ["
    assert key in proof
    rejected(proof.replace(key, key + f"({at['acquire_hopIntoPool']}, 0), "), {"routeLimits"})
    print("Verified eight metered routes, rejected a changed PUSH32 limit and wrong entry, peer and limit costs")


if __name__ == "__main__":
    main()
