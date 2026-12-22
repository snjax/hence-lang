"""Exercise deposit inference on the production DSL and a different fee and event."""
import argparse
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, fixed_deposit, lift_graph, lift_kernel, regions, three_pool

MODULE = "Hence.ThreePool.Storage"
# Keep an independent model for inference tests. The production plan comes
# from ThreePool.storage and the source may use different method ordering.
VARIANT = """
open Hence DSL.Fixed DSL.ThreePool DSL.ThreePool.Math
open scoped DSL.Fixed
def adjusted : Event := ⟨"Contributed",[(.scalar .address,true),(.vector .uint 3,false),(.vector .uint 3,false),(.scalar .uint,false),(.scalar .uint,false)]⟩
def deposits : List (Endpoint Pool) := api (s,msg) {
  external add_liquidity(amounts: uint256[3], minimum: uint256) => do
    require (!s.killed)
    let rate ← mulDiv s.fee 7 8
    let amp ← s.amp msg.time
    let supply ← s.supply
    let d0 ← if supply = 0 then some 0 else getD_mem s.balances amp
    let amounts := triple amounts
    let balances ← each fun i => do
      let n := amounts.get i
      require (supply ≠ 0 ∨ n > 0)
      let received ← if n = 0 then pure 0 else s.collect msg i n
      return ← add (s.balances.get i) received
    let net ← mint s.balances balances amp rate s.adminFee supply d0
    insist (net.shares ≥ minimum) "Slippage screwed you"
    s.issue msg net.shares
    let total ← add supply net.shares
    emit {s with balances := net.reserves} adjusted
      ([msg.sender] ++ words amounts ++ words net.fees ++ [net.invariant,total])
}
"""
INFER = """
#eval writeDeposit (infer_deposit deposits selecting [0] using ThreePool.storage
    with_kernels Math.ramp, Math.getD_mem, Math.mint)
"""


def variants(changes):
    source = fixed_deposit.driver(MODULE) + "set_option linter.unusedVariables false\n"
    for i, (old, new) in enumerate(changes):
        assert not old or VARIANT.count(old) == 1
        source += f"namespace Test{i}\n" + VARIANT.replace(old, new) + INFER + f"end Test{i}\n"
    return fixed._lake("env", "lean", "--stdin", source=source)


def proposals(helpers, ramp):
    incompatible = [
        ("s.collect msg i n", "s.collect msg 0 n"),
        ("net.shares ≥ minimum", "net.invariant ≥ minimum"),
        ("s.issue msg net.shares", "s.issue msg net.invariant"),
        ("add supply net.shares", "add supply net.invariant"),
        ("words net.fees", "words net.reserves"),
        ("balances := net.reserves", "balances := net.fees"),
    ]
    reverse = "amounts.get (if i == 0 then 2 else if i == 1 then 1 else 0)"
    rows = variants([("", ""), ("amounts.get i", reverse), *incompatible]).splitlines()
    plan, reordered = (fixed_deposit.Deposit.parse(json.loads(row), helpers, ramp) for row in rows[:2])
    assert plan.amounts == (0, 1, 2) and reordered.amounts == (2, 1, 0)
    for row, change in zip(rows[2:], incompatible, strict=True):
        try:
            fixed_deposit.Deposit.parse(json.loads(row), helpers, ramp)
        except ValueError:
            continue
        raise AssertionError(f"accepted incompatible deposit {change}")

    errors = [
        ("then some 0", "then some 1", "expected a zero result without external effects"),
        ("n > 0", "n ≥ 0", "expected a nonzero contribution on bootstrap"),
        ("(s.balances.get i) received", "(s.balances.get i) n", "expected the checked reserve increase"),
        ("s.adminFee supply d0", "s.adminFee supply supply", "unexpected operand of the change kernel"),
    ]
    try:
        variants([(old, new) for old, new, _ in errors])
    except RuntimeError as exc:
        assert all(error in str(exc) for _, _, error in errors), exc
    else:
        raise AssertionError("expected invalid deposit control flow to fail inference")
    return plan, reordered


def assemble(plan):
    """Replace only the inferred action. Compile the complete image and lift from its bytes."""
    with patch.object(three_pool, "deposit", return_value=plan):
        runtime, labels, _ = three_pool.runtime()
    kernels = {k.pc: (k.name, k.arity) for k in lift_kernel.solvers(runtime, updates=True)}
    kernels[labels["ramp"]] = ("amplifier", 5)
    trace = lift_graph.lift(runtime, labels[plan.name + ".body"], kernels=kernels, effects=True)
    return runtime, labels, trace.lean("Remote.Sequence")


def replay(trace):
    """Apply the same replay tactic as production to the altered event and rate."""
    fixed._lake("build", "Hence.ThreePool.Deposit")
    source = f"""
import Hence.ThreePool.Deposit
{VARIANT}
namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof DSL.ThreePool DSL.ThreePool.Math
open IR.Auto.FrameProof.Remote IR.Auto.FrameProof.Remote.Sequence
set_option maxHeartbeats 36000000
set_option maxRecDepth 64000
def candidate : Remote.Sequence.Trace := {trace}
example : obligations (Remote.Sequence.Semantics (Eventful.Ready singleWriteWords storage) storage)
    deposits [candidate] := by
  replay_batch_entry 3 Pool.killed using candidate storage
    with [singleWriteWords,ampWords,remoteWords,Triple.Fits]
    trace_rules [amplifier,invariantD,Math.invariantKernel]
    model [triple,Pool.amp,Pool.supply,Assets.read,Assets.totalSupply,lpRate,mulDiv,Triple.get]
    initial_rules [getD_mem,norm,zipCoins,perCoin,Triple.get,mulDiv,unit,rate,precision]
    collect_rules unpackEach Triple.get [Pool.collect,Assets.transferFrom,Assets.move,Pool.funds,Assets.read,Assets.balanceOf]
    arith_rules mint [lpRate,lpQuote,settle,getD_mem,norm,zipCoins,perCoin,Triple.get,mulDiv,
      unit,rate,precision,charge,feeDenominator]
    post_rules [Pool.issue,Assets.issue,Assets.move]
    events [emit,DSL.ThreePool.words,adjusted]
end Hence.ThreePool
"""
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)


def simulate(code):
    """Compare issuance, reserves, logs and actual child frames with an integer oracle."""
    from experiment.curve import bench as suite

    def invariant(balances):
        xp = [x * (10**18 // u) for x, u in zip(balances, suite.UNIT, strict=True)]
        total = d = sum(xp)
        ann = 3 * suite.A
        for _ in range(255):
            old = product = d
            for x in xp:
                product = product * d // (3 * x)
            d = (ann * total + 3 * product) * d // ((ann - 1) * d + 4 * product)
            if abs(old - d) <= 1:
                return d
        raise AssertionError("invariant failed to converge")

    images = {"variant.init": "0x" + three_pool.creation(code).hex(), "variant.runtime": "0x" + code.hex()}
    default = suite.bytecode
    with suite.anvil() as node:
        def keccak(data):
            return bytes.fromhex(node.rpc("web3_sha3", "0x" + data.hex())[2:])

        def image(name):
            return images[name] if name in images else default(name)

        with patch.object(suite, "keccak256", keccak), patch.object(suite, "bytecode", image):
            pool, coins, lp, _ = suite.setup(node, "variant")
            topic = "0x" + keccak(b"Contributed(address,uint256[3],uint256[3],uint256,uint256)").hex()
            sig = "add_liquidity(uint256[3],uint256)"

            def reject(amounts, minimum=0):
                before = suite.observe(node, pool, coins, lp)
                receipt = node.tx(pool, suite.data(sig, *amounts, minimum), success=False)
                assert not receipt["logs"] and suite.observe(node, pool, coins, lp) == before

            seed = [10**6 * u for u in suite.UNIT]
            reject([*seed[:2], 0])
            for amounts in [seed, [1000 * suite.UNIT[0], 0, 0], [0, 0, 1000 * suite.UNIT[2]]]:
                before = suite.observe(node, pool, coins, lp)
                old, supply = before["reserves"], before["lpSupply"]
                updated = [x + n for x, n in zip(old, amounts, strict=True)]
                d1 = invariant(updated)
                if supply:
                    d0 = invariant(old)
                    fees = [abs(d1*x//d0 - u) * (suite.FEE*7//8) // 10**10
                            for x, u in zip(old, updated, strict=True)]
                    priced = invariant([x-f for x, f in zip(updated, fees, strict=True)])
                    shares = (priced-d0)*supply//d0
                else:
                    fees, shares = [0]*3, d1
                reject(amounts, shares+1)
                receipt = node.tx(pool, suite.data(sig, *amounts, shares))
                event = receipt["logs"][-1]
                assert event["address"] == pool and event["topics"] == [topic, "0x" + suite.words(node.sender)]
                assert event["data"] == "0x" + suite.words(*amounts, *fees, d1, supply+shares)
                state = suite.observe(node, pool, coins, lp)
                assert state["lpBalance"] - before["lpBalance"] == state["lpSupply"] - supply == shares
                assert state["reserves"] == [u-f*suite.ADMIN_FEE//10**10
                                             for u, f in zip(updated, fees, strict=True)]
                expected = [("STATICCALL", lp, suite.data("totalSupply()"))]
                for i, amount in enumerate(amounts):
                    assert state["inPool"][i] - before["inPool"][i] == amount
                    assert before["wallet"][i] - state["wallet"][i] == amount
                    if amount:
                        reads = [("STATICCALL", coins[i], suite.data("balanceOf(address)", pool))] if i == 2 else []
                        move = ("CALL", coins[i], suite.data("transferFrom(address,address,uint256)",
                                                              node.sender, pool, amount))
                        expected.extend([*reads, move, *reads])
                expected.append(("CALL", lp, suite.data("mint(address,uint256)", node.sender, shares)))
                trace = node.rpc("debug_traceTransaction", receipt["transactionHash"], {"tracer": "callTracer"})
                actual = [(c["type"], c["to"], c["input"]) for c in trace["calls"]]
                assert actual == expected, (actual, expected)
            reject([0]*3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="check the altered model against its lifted trace")
    parser.add_argument("--anvil", action="store_true", help="check child calls, fees, LP issuance and rollback")
    args = parser.parse_args()
    plan = three_pool.deposit()
    other, reordered = proposals(three_pool.external(), three_pool.amplification())
    assert plan.name == other.name and plan.selector == other.selector
    assert plan.reason == other.reason and plan.topic != other.topic
    assert (plan.multiplier, other.multiplier, plan.divisor, other.divisor) == (3, 7, 8, 8)
    code, labels, trace = assemble(plan)
    anchor = min(labels[k] for k in ("getD", "solveY", "ramp"))
    assert regions.image(code, anchor) in (ROOT / "Hence/ThreePool/Code.lean").read_text()
    assert f"  {trace}\n" in (ROOT / "Hence/ThreePool/DepositHints.lean").read_text()
    alternate, _, changed = assemble(other)
    assert code != alternate and trace != changed
    permuted, _, moved = assemble(reordered)
    assert alternate != permuted and changed != moved
    if args.linked:
        replay(changed)
    if args.anvil:
        simulate(alternate)
    print("Fixed deposits: exact bytes and trace, changed fee and event, permutation and ten negative controls")


if __name__ == "__main__":
    main()
