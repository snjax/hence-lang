"""Replay direct calls through admission and recover their real DSL pricing continuations."""
import re
import subprocess

import market_replay as replay
from test_market_reserve import accepted
from test_market_trades import certificate as interaction

MODULE = "FormalEVM.IR.Auto.ServiceTradeSource"


# Keep the compared suffix, outputs and names identical, varying only the
# index of a demand. An absent ABI word cannot justify dropping the demand.
INDEX_CHECK = """open DSL.Exchange.Full in
#guard trades.all fun r =>
  let build := Trade.Build.entry r.order
  let rest := (Trade.Build.actions r.order).dropWhile (· != Liquidity.Term.readReserve)
  let test := fun i =>
    let g := IR.Auto.ServiceReplay.Guard.notSelf i
    let e := {build with name := r.name, body := .finish (g.demand :: rest) (Trade.Build.values r.order)}
    ({r with guards := [g]}).matchesEntry e
  test (build.inputs.length - 1) && !(test build.inputs.length)
"""


def certificate(source, plan, code, labels):
    text = interaction(source, plan, code, labels)
    claim = replay.market_trades.claim(labels, execution=True)
    old = f"theorem delivered : {claim} := direct.execution"
    new = claim.replace("ServiceTrades.Execution", "ServiceTradeSource.Pricing")
    assert text.count(old) == 1 and new != claim
    return f"import {MODULE}\n" + text.replace(
        old, INDEX_CHECK + f"theorem delivered : {new} := (IR.Auto.ServiceTradeEntry.certify direct.execution).pricing")


def rejected(stale):
    try:
        replay.check(stale)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        failures = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", out)
        lines = stale.splitlines()
        assert failures and all(lines[int(n)-1].strip() == "parsed := by native_decide" and
                                "native_decide" in why for n, why in failures), out
    else:
        raise AssertionError("accepted a mismatched source body")


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    renamed = source.replace("tokenToEthSwapOutput", "exitExactly")
    old = "deadline >= block.timestamp && eth > 0"
    new = "maxTokens > 0 && deadline > block.timestamp && eth > 0"
    variant = renamed.replace(old, new, 1)
    # Both ordinary payable entries and receive() expand the same
    # transition. Duplicate a check in receive itself as well.
    call = "ethInput(1, block.timestamp, msg.sender)"
    extra = "require msg.value > 0"
    reordered = variant.replace("deadline >= block.timestamp && msg.value > 0 && minTokens > 0",
                                "minTokens > 0 && msg.value > 0 && deadline >= block.timestamp && msg.value > 0", 1)
    changed = reordered.replace(call, f"{extra}\n    {call}", 1)
    base, before, other = replay.market.trade_plans([source, variant, changed])
    assert other["direct"][0]["guards"].count(["value", 0]) == 2
    assert replay.market.link_runtime(other) == replay.market.link_runtime(before)
    original, sites, _ = replay.market.link_runtime(base)
    code, at, _ = replay.market.link_runtime(other)
    assert code != original and at["acquireTO"] != sites["acquireTO"]
    route, = [row for row in other["direct"] if row["name"] == "exitExactly"]
    assert ["after", 2] in route["guards"] and ["positive", 1] in route["guards"]
    accepted(certificate(source, base, original, sites))
    accepted(certificate(changed, other, code, at))

    # Reject a stale direct limit or a different condition that affects
    # only receive(). The source/plan link must catch either mismatch even
    # though the ABI, selector table, lock sites and path witnesses agree.
    rejected(certificate(changed.replace(new, old, 1), other, code, at))
    stronger = changed.replace(f"{extra}\n    {call}", f"require msg.value > 1\n    {call}", 1)
    assert stronger != changed
    rejected(certificate(stronger, other, code, at))
    # Keep the ABI and every pre-reserve check while changing the amount
    # returned by the renamed method. This must fail at the source link.
    wrong = changed.replace("return sold\n  }\n\n  external exitExactly",
                            "return maxTokens\n  }\n\n  external exitExactly", 1)
    assert wrong != changed
    rejected(certificate(wrong, other, code, at))
    print("Direct trade entry and DSL pricing replayed on both services, stale guards and output rejected")


if __name__ == "__main__":
    main()
