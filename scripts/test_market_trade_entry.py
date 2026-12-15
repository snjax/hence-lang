"""Replay the universal pre-acquire interface on two independently linked services."""
import re
import subprocess

import market_replay as replay
from test_market_reserve import accepted
from test_market_trades import certificate as interaction

MODULE = "FormalEVM.IR.Auto.ServiceTradeEntry"


def certificate(source, plan, code, labels):
    text = interaction(source, plan, code, labels)
    claim = replay.market_trades.claim(labels, execution=True)
    old = f"theorem delivered : {claim} := direct.execution"
    new = claim.replace("ServiceTrades.Execution", "ServiceTradeEntry.Certificate")
    assert text.count(old) == 1 and new != claim
    return f"import {MODULE}\n" + text.replace(
        old, f"theorem delivered : {new} := IR.Auto.ServiceTradeEntry.certify direct.execution")


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    renamed = source.replace("tokenToEthSwapOutput", "exitExactly")
    changed = renamed.replace("deadline >= block.timestamp && eth > 0",
                              "maxTokens > 0 && deadline > block.timestamp && eth > 0", 1)
    base, other = replay.market.trade_plans([source, changed])
    original, sites, _ = replay.market.link_runtime(base)
    code, at, _ = replay.market.link_runtime(other)
    assert code != original and at["acquireTO"] != sites["acquireTO"]
    route, = [row for row in other["direct"] if row["name"] == "exitExactly"]
    assert ["after", 2] in route["guards"] and ["positive", 1] in route["guards"]
    accepted(certificate(source, base, original, sites))
    accepted(certificate(changed, other, code, at))

    # Preserve the ABI, selector table, lock sites and path witnesses. Only
    # the original source-level limit and inclusive deadline disagree.
    stale = certificate(renamed, other, code, at)
    try:
        replay.check(stale)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        failures = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", out)
        lines = stale.splitlines()
        assert failures and all(lines[int(n)-1].strip() == "parsed := by native_decide" and
                                "native_decide" in why for n, why in failures), out
    else:
        raise AssertionError("accepted a stale deadline and limit guard")
    print("Direct trade entry and receive replayed on both services, stale guards rejected")


if __name__ == "__main__":
    main()
