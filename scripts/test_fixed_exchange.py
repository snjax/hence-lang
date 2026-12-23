"""Reinfer every pair and compare a different Fixed settlement to its emitted bytes."""
import argparse
from itertools import permutations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import checked, fixed, fixed_exchange, generate, lift_graph, three_pool

# Same selector, different calldata positions, charge operands and event.
VARIANT = """
open Hence DSL.Fixed DSL.ThreePool DSL.ThreePool.Math
open scoped DSL.Fixed
def adjusted : Event := ⟨"Adjusted",[(.scalar .address,true),(.scalar .int128,false),(.scalar .uint,false),(.scalar .int128,false),(.scalar .uint,false)]⟩
def trades : List (Endpoint Pool) := api (s,msg) {
  external exchange(i: int128, j: int128, minimum: uint256, dx: uint256) => do
    require (!s.killed)
    let i ← index i 3
    let j ← index j 3
    require (i ≠ j)
    let amp ← s.amp msg.time
    let received ← s.collect msg i dx
    let (dy,admin) ← Math.exchange s.balances amp s.adminFee s.fee i j received
    insist (dy ≥ minimum) "Exchange resulted in fewer coins than expected"
    let incoming ← add (s.balances.get i) received
    let outgoing ← sub (← sub (s.balances.get j) dy) admin
    s.pay msg j dy
    emit {s with balances := (s.balances.set i incoming).set j outgoing}
      adjusted [msg.sender,i,dx,j,dy]
}
"""
ROUNDING = """
open Hence DSL.ThreePool DSL.ThreePool.Math
def rounded (a b : Nat) : Option Nat := do div (← add (← mul a b) 9999999999) 10000000000
def roundedTrade (b : Triple) (amp fee admin i j received : Nat) : Option (Nat × Nat) := do
  let g ← gross (← norm b) amp i j received false
  let f ← rounded g fee
  let dy ← payout j (← sub g f)
  let retained ← payout j (← rounded f admin)
  return (dy,retained)
""" + VARIANT.replace("Math.exchange", "roundedTrade")
INFER = """
#eval IR.Auto.Exchange.exportPlan (infer_exchange trades selecting [0] using ThreePool.storage
    with_kernels Math.ramp, Math.norm, Math.gross)
"""
MODULE = "Hence.ThreePool.Storage"


def proposals(helpers, ramp):
    changes = [
        ("collect msg i", "collect msg j"),
        ("pay msg j", "pay msg i"),
        ("dy ≥ minimum", "dy ≥ dx"),
        ("dy ≥ minimum", "dy < minimum"),
        ("add (s.balances.get i) received", "add (s.balances.get i) dx"),
        ("dy) admin", "dy) dy"),
        ("set j outgoing", "set j incoming"),
        ("msg.sender,i,dx", "msg.sender,j,dx"),
    ]
    header = fixed_exchange.driver(MODULE)
    source = header + "set_option linter.unusedVariables false\n"
    for k, (old, new) in enumerate([("", ""), *changes]):
        assert not old or VARIANT.count(old) == 1
        source += f"namespace Test{k}\n" + VARIANT.replace(old, new) + INFER + f"end Test{k}\n"
    source += ROUNDING + INFER
    rows = fixed._lake("env", "lean", "--stdin", source=source).splitlines()
    # Changing only the numerator must be detected on all six lanes. A
    # different bias for the admin share would silently split the rule.
    rounded = json.loads(rows.pop())
    policy = fixed_exchange.Exchange.parse(rounded, helpers, ramp)
    assert (policy.denominator, policy.bias) == (10**10, 10**10 - 1)
    shifts = [args[2] for kind, args in rounded["cases"][-1]["steps"]
              if kind == "calc" and args[0] == "add" and args[2][0] == "lit"]
    assert shifts == [["lit", policy.bias]] * 2
    # The normalizer puts the bias first to match EVM stack order. It is
    # still the same policy if only one inference path commutes the sum.
    for kind, args in rounded["cases"][-1]["steps"]:
        if kind == "calc" and args[0] == "add" and args[2][0] == "lit":
            args[1], args[2] = args[2], args[1]
    assert fixed_exchange.Exchange.parse(rounded, helpers, ramp) == policy
    for bias, reason in ((policy.denominator, "below the denominator"),
                         (policy.bias - 1, "inconsistent fee")):
        shifts[-1][1] = bias
        try:
            fixed_exchange.Exchange.parse(rounded, helpers, ramp)
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError("accepted an inconsistent admin fee")
    shifts[0][1] = shifts[1][1]
    try:
        fixed_exchange.Exchange.parse(rounded, helpers, ramp)
    except ValueError as exc:
        assert "different settlements" in str(exc), exc
    else:
        raise AssertionError("accepted a differently rounded pair")
    assert len(rows) == 1 + len(changes)
    data = json.loads(rows[0])
    plan = fixed_exchange.Exchange.parse(data, helpers, ramp)
    assert plan.bias == 0
    assert three_pool.shared_quote([policy, policy]) is policy
    assert three_pool.shared_quote([plan, plan]) is plan
    try:
        three_pool.shared_quote([plan, policy])
    except ValueError as exc:
        assert "inconsistent quote units" in str(exc), exc
    else:
        raise AssertionError("one quote was used for incompatible rounding rules")
    # Even one altered lane cannot share the other five payout branches.
    test, = [args[0] for name, args in data["cases"][-1]["steps"] if name == "limit"]
    test[0] = "lt"
    try:
        fixed_exchange.Exchange.parse(data, helpers, ramp)
    except ValueError as exc:
        assert "different settlements" in str(exc), exc
    else:
        raise AssertionError("accepted a single strict pair")
    for row, change in zip(rows[1:], changes, strict=True):
        try:
            fixed_exchange.Exchange.parse(json.loads(row), helpers, ramp)
        except ValueError:
            continue
        raise AssertionError(f"accepted incompatible settlement {change}")
    try:
        bad = VARIANT.replace("s.fee i j received", "s.fee i j dx")
        fixed._lake("env", "lean", "--stdin", source=header + bad + INFER)
    except RuntimeError as exc:
        assert "unexpected operands in normalized price" in str(exc), exc
    else:
        raise AssertionError("accepted a price using nominal instead of observed credit")
    return plan


def assemble(code, labels, plan):
    start, end = labels[plan.name + ".body"], labels["remove_liquidity"]
    img = generate.Image()
    img.emit("STOP " * start)
    tokens = []

    def emit(text):
        tokens.extend(checked.checked(text, "reject").split())

    plan.emit(lambda _: emit("1 0 TSTORE"), emit, call=three_pool.call, amp=128, gross=224,
              fees=512, offset=608, reject=three_pool.BAD, done=three_pool.END,
              sites=("swapAmp", "received", "traded", "paid", "swapSlip"))
    local = {t[:-1] for t in tokens if t.endswith(":")}
    img.emit(" ".join(str(labels[t[1:]]) if t.startswith("@") and t[1:] not in local else t
                      for t in tokens))
    body = img.link()[start:]
    assert len(body) == end - start
    runtime = code[:start] + body + code[end:]
    kernels = {labels["ramp"]: ("amplifier", 5), labels["gross"]: ("tradeKernel", 7)}
    trace = lift_graph.lift(runtime, start, kernels=kernels, effects=True).lean("Remote.Sequence")
    return runtime, trace


def replay(trace):
    """Check model alignment on the measured-input branch of the altered trace."""
    fixed._lake("build", "Hence.ThreePool.Exchange")
    source = f"""
import Hence.ThreePool.Exchange
{VARIANT}
namespace Hence.ThreePool
open EVM IR IR.Auto IR.Auto.FrameProof IR.Auto.FrameProof.Remote.Sequence
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
def candidate : Remote.Sequence.Trace := {trace}
example : obligations
    (fun d t => pair (Eventful.Ready tradeWords storage) storage d t 4 36 2 0)
    trades [candidate] := by
  replay_indexed Pool.killed using candidate storage
    with [tradeWords,ampWords,remoteWords,Triple.Fits]
    trace_rules [amplifier,tradeKernel,tradeDomain,tradeArgs,IR.Auto.FrameProof.Chain.kernel,Math.Quote.valid]
    model [Pool.amp,Pool.collect,Pool.funds,Assets.read,Assets.move,Assets.transferFrom,
      Assets.balanceOf]
    arith_rules exchange [exchangeBlocks,Math.mulDiv,Math.unit,Math.rate,Math.precision,
      Math.Triple.get,Math.charge,Math.payout,Math.feeDenominator]
    post_rules [Pool.pay,Assets.move,Assets.transfer,emit,adjusted,Math.Triple.set,Math.Triple.get]
end Hence.ThreePool
"""
    fixed._lake("env", "lean", "--trust=0", "--stdin", source=source)
    # The candidate and its lifted paths still agree with each other.
    # Only the selected model now requires a strict payout on every lane.
    strict = source.replace("dy ≥ minimum", "minimum < dy")
    assert strict != source
    try:
        fixed._lake("env", "lean", "--trust=0", "--stdin", source=strict)
    except RuntimeError as exc:
        assert "could not unify the conclusion of `@branchInsist`" in str(exc), exc
    else:
        raise AssertionError("accepted inclusive bytecode for a strict minimum")


def rounding_boundaries(node):
    """Execute the checked numerator on both sides of rounding and overflow boundaries."""
    from experiment.curve import bench as suite

    d, addr = 20_000_000_000, "0x" + "12" * 20
    for bias in (0, d // 2, d - 1):
        img = generate.Image()
        ops = f"{d} 0 LOAD 32 LOAD {checked.rounded_product(bias)} DIV 0 STORE 32 0 RETURN"
        img.emit(checked.checked(ops + " reject: DEST 0 0 REVERT", "reject"))
        node.rpc("anvil_setCode", addr, "0x" + img.link().hex())
        boundary = (d - bias + suite.FEE - 1) // suite.FEE
        cases = [(n, suite.FEE) for n in (0, boundary - 1, boundary, boundary + 1, 5000, 5001)]
        cases += [(suite.MAX, 0), (suite.MAX - bias, 1), (suite.MAX, 1), (2**255, 2)]
        if bias:
            cases.append((suite.MAX - bias + 1, 1))
        for amount, rate in cases:
            numerator = amount * rate + bias
            expected = {"revert": "0x"} if numerator > suite.MAX else suite.hexword(numerator // d)
            assert node.call(addr, "0x" + suite.words(amount, rate)) == expected, (bias, amount, rate)


def simulate(code):
    """Deploy the new arm, then check the swapped charge fields against the integer oracle."""
    from experiment.curve import bench as suite
    from unittest.mock import patch

    images = {"variant.init": "0x" + three_pool.creation(code).hex(), "variant.runtime": "0x" + code.hex()}
    default = suite.bytecode
    with suite.anvil() as node:
        rounding_boundaries(node)

        def keccak(data):
            return bytes.fromhex(node.rpc("web3_sha3", "0x" + data.hex())[2:])

        def image(name):
            return images[name] if name in images else default(name)

        with patch.object(suite, "keccak256", keccak), patch.object(suite, "bytecode", image):
            pool, coins, lp, _ = suite.setup(node, "variant")
            node.tx(pool, suite.data("add_liquidity(uint256[3],uint256)", *[10**6 * u for u in suite.UNIT], 0))
            sig = "exchange(int128,int128,uint256,uint256)"
            topic = "0x" + keccak(b"Adjusted(address,int128,uint256,int128,uint256)").hex()
            for i, j in permutations(range(3), 2):
                before = suite.observe(node, pool, coins, lp)
                dx = 1000 * suite.UNIT[i]
                result = suite.quote(before["reserves"], suite.A, suite.ADMIN_FEE, suite.FEE, i, j, dx)
                dy = result["exchange"]
                failed = node.tx(pool, suite.data(sig, i, j, dy + 1, dx), success=False)
                assert not failed["logs"] and suite.observe(node, pool, coins, lp) == before
                receipt = node.tx(pool, suite.data(sig, i, j, dy, dx))
                event = receipt["logs"][-1]
                assert event["address"] == pool and event["topics"] == [topic, "0x" + suite.words(node.sender)]
                assert event["data"] == "0x" + suite.words(i, dx, j, dy)
                state = suite.observe(node, pool, coins, lp)
                for field, sign in (("wallet", -1), ("inPool", 1), ("reserves", 1)):
                    expected = before[field].copy()
                    expected[i] += sign * dx
                    expected[j] -= sign * dy
                    if field == "reserves":
                        expected[j] -= result["admin"]
                    assert state[field] == expected, (field, i, j, state[field], expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true",
                        help="check agreement of the lifted 2→0 trace with the altered Fixed model in Lean")
    parser.add_argument("--anvil", action="store_true",
                        help="deploy the variant and check settlement and slippage for all six pairs")
    args = parser.parse_args()
    helpers, ramp = three_pool.external(), three_pool.amplification()
    plan = fixed_exchange.load(MODULE, "Hence.DSL.ThreePool.methods", 6, "Hence.ThreePool.storage",
                               helpers, ramp, kernels=["Hence.DSL.ThreePool.Math." + k
                                                       for k in ("ramp", "norm", "gross")])
    other = proposals(helpers, ramp)
    assert plan.name == other.name and plan.selector == other.selector
    assert plan.reason == other.reason and plan.topic != other.topic
    assert (other.amount, other.minimum, other.fee, other.admin) == (3, 2, 7, 6)
    code, labels, _ = three_pool.runtime()
    raw, trace = assemble(code, labels, plan)
    assert code == raw
    assert f"  {trace}\n" in (ROOT / "Hence/ThreePool/TradeHints.lean").read_text()
    alternate, changed = assemble(code, labels, other)
    assert code != alternate and trace != changed
    if args.linked:
        replay(changed)
    if args.anvil:
        simulate(alternate)
    print("Fixed exchanges: exact bytes and trace, all pairs inferred, variant and negative controls")


if __name__ == "__main__":
    main()
