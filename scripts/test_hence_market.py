"""Check all three market sources through the CLI and replay the edited package."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import lake_build
import verify_market as market
from verify_market_entry import SOURCE_BINDING


def edits(original):
    lp, exchange, actions = market.SOURCES
    return {
        lp: (original[lp].replace(b"move(", b"reallocate(")
             .replace(b"let sender =", b"let holder =").replace(b"(sender, to,", b"(holder, to,")
             .replace(b"let spender =", b"let delegate =")
             .replace(b"amount <= limit(owner, spender)", b"amount <= limit(owner, delegate)")
             .replace(b"limit(owner, spender) -= amount", b"limit(owner, delegate) -= amount")),
        exchange: (original[exchange].replace(b"numerator", b"dividend")
                   .replace(b"denominator", b"divisor")),
        actions: original[actions].replace(b"msg.value >= 1000000000", b"msg.value >= 7000000001"),
    }


def move_transitions(files):
    """Move a shared recipient check to the base and rename both price helpers."""
    _, base, extension = market.SOURCES
    actions = files[extension]
    start = actions.index(b"  transition checkRecipient(")
    end = actions.index(b"  transition ethInput(")
    exchange = files[base].rstrip().removesuffix(b"}") + actions[start:end] + b"}\n"
    actions = actions[:start] + actions[end:]
    def rename(text):
        return text.replace(b"inputPrice(", b"quoteIn(").replace(b"outputPrice(", b"quoteOut(")
    return {**files, base: rename(exchange), extension: rename(actions)}


def divergent_transition(exchange):
    # Keep all public quotes identical. Only ExchangeActions will call the
    # second definition of the formula. The two standalone ASTs still match.
    start = exchange.index(b"  transition inputPrice(")
    end = exchange.index(b"  transition outputPrice(")
    altered = exchange[start:end].replace(b"997", b"998")
    return exchange.replace(b"inputPrice(", b"quoteInput(").replace(
        b"  transition outputPrice(", altered + b"  transition outputPrice(")


def reject_unlinked_sources(files, witness=None):
    # Bypass the planner. The exact generated certificate should pass both
    # independent module checks and fail only at the combined service.
    proof = f"""import Hence.DSL.Exchange.Sources
set_option maxRecDepth 160000
set_option maxHeartbeats 80000000
namespace Hence.Request
{market.source_literals(files)}
end Hence.Request
namespace Hence.Candidate
{market.literal("raw", "List Nat", witness) if witness else "def raw := Request.actions"}
end Hence.Candidate
{SOURCE_BINDING}"""
    result = lake_build.run(market.ROOT, "env", "lean", "--trust=0", "--stdin",
                            input=proof, text=True, capture_output=True)
    out = result.stdout + result.stderr
    errors = re.findall(r":(\d+):\d+: error: ([^\n]+)", out)
    assert result.returncode == 1 and len(errors) == 1, out
    line, message = errors[0]
    assert "Tactic `native_decide` evaluated" in message, out
    assert proof.splitlines()[int(line) - 1].strip() == "linked := by native_decide", out


def hence(cwd, *args, reject=False):
    result = subprocess.run([sys.executable, "-B", market.ROOT / "scripts/hence_alpha.py", *args],
                            cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert result.returncode == (1 if reject else 0), (args, result.returncode, result.stdout)
    assert "Traceback (most recent call last)" not in result.stdout, result.stdout
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--explain-only", action="store_true")
    options = parser.parse_args()
    original = market.read(market.ROOT / "examples/historical", market.SOURCES)
    changed = edits(original)
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        source, folder = cwd / "sources", cwd / "package"
        source.mkdir()
        for name, data in original.items():
            (source / name).write_bytes(data)
        strict = ("explain", source, "--engine", "market")
        original_profile = hence(cwd, *strict)
        assert "Market.Delivery" in original_profile and "Trust    kernel" in original_profile
        reference = original_profile.split("Methods  ")[1].strip()
        # Check each file independently, so one mismatch cannot mask a missing check.
        for name, data in changed.items():
            assert data != original[name], name
            (source / name).write_bytes(data)
            assert f"requires the reference {name}" in hence(cwd, *strict, reject=True)
            (source / name).write_bytes(original[name])

        native = (*strict, "--trust", "native")
        lp, exchange, actions = market.SOURCES
        for name in (lp, exchange):
            (source / name).write_bytes(changed[name])
        # Neither a neighbouring Lean file nor DSL bytes are executable input.
        marker = cwd / "ran"
        script = f'#eval IO.FS.writeFile "{marker}" "unexpected"\n'.encode()
        (source / "Certificate.lean").write_bytes(script)
        explained = hence(cwd, *native)
        assert "Market.ModelDelivery" in explained and "Trust    native" in explained
        assert explained.split("Methods  ")[1].strip() == reference
        (source / actions).write_bytes(original[actions] + b"\n" + script)
        hence(cwd, *native, reject=True)
        assert not marker.exists()
        (source / "Certificate.lean").unlink()
        for name, data in changed.items():
            (source / name).write_bytes(data)
        assert "Different Exchange model" in hence(cwd, *native, reject=True)
        flags = ("--engine", "market-slices")
        explanation = hence(cwd, "explain", source, *flags)
        assert "PARTIAL" in explanation and explanation.split("Methods  ")[1].strip() == reference
        for name, before, after in (("Exchange.hence", b"997 * y", b"998 * y"),
                                    ("LiquidityToken.hence", b"amount <= src.units", b"amount < src.units")):
            assert before in changed[name], name
            (source / name).write_bytes(changed[name].replace(before, after))
            hence(cwd, "explain", source, *flags, reject=True)
            (source / name).write_bytes(changed[name])
        exchange = source / "Exchange.hence"
        exchange.write_bytes(divergent_transition(changed[exchange.name]))
        error = hence(cwd, "explain", source, *flags, reject=True)
        assert "unsupported change to transitions used in ExchangeActions.hence" in error, error
        reject_unlinked_sources(market.read(source, market.SOURCES))
        # One extra check before a real child frame and one stronger check
        # after the reply must be certified in distinct parts of the trace.
        original_actions = (changed["ExchangeActions.hence"]
                            .replace(b"let target = findExchange(asset)",
                                     b"require asset != zero\n    let target = findExchange(asset)", 1)
                            .replace(b"deadline >= block.timestamp && bought > 0 && maxEth > 0",
                                     b"deadline > block.timestamp && bought > 0 && maxEth > 0"))
        changed["ExchangeActions.hence"] = original_actions
        changed = move_transitions(changed)
        for name, data in changed.items():
            (source / name).write_bytes(data)
        assert hence(cwd, "explain", source, *flags).split("Methods  ")[1].strip() == reference
        # A stale, valid standalone extension cannot discharge the combined
        # source check if a newly imported predicate changed.
        mismatch = changed[exchange.name].replace(b"recipient != self && ", b"")
        assert mismatch != changed[exchange.name]
        reject_unlinked_sources({**changed, exchange.name: mismatch}, original_actions)
        print("Checked kernel and native market profiles, inert input, moved predicates, renamed prices and edited floor", flush=True)
        if options.explain_only:
            return

        checked = None
        for command in ("build", "verify"):
            out = hence(cwd, command, source, folder, *flags, "--trust", "native")
            report = json.loads(out.splitlines()[-1])
            assert report["scope"] == "market-linked-slices"
            assert report["trust"]["policy"] == "native"
            assert sum("Candidate.sources." in item["name"]
                       for item in report["trust"]["additional"]) == 3
            assert report["coverage"]["initialPayment"] == {
                "comparison": ">=", "amount": 7000000001, "effectiveMinimum": 7000000001}
            caps = report["coverage"]["localFrameGasCaps"]
            getters = ("name()", "symbol()", "decimals()", "totalSupply()", "balanceOf(address)",
                       "allowance(address,address)", "factoryAddress()", "tokenAddress()")
            updates = ("setup(address)", "transfer(address,uint256)", "approve(address,uint256)",
                       "transferFrom(address,address,uint256)")
            assert caps == {**dict.fromkeys(getters, 2942), **dict.fromkeys(updates, 76115)}
            quotes = report["coverage"]["quoteFrameGas"]
            assert quotes["sufficient"] == {
                f"get{direction}{kind}Price(uint256)": gas
                for direction in ("EthToToken", "TokenToEth")
                for kind, gas in (("Input", 17817), ("Output", 18179))}
            assert not quotes["boundsConsumption"]
            swaps = report["coverage"]["directFrameGas"]
            assert not swaps["boundsConsumption"]
            assert set(swaps["sufficient"]) == set(report["coverage"]["checkedFields"]["swap"])
            assert swaps["sufficient"]["receive()"] == 8843416
            assert swaps["sufficient"]["ethToTokenTransferOutput(uint256,uint256,address)"] == 11189503
            routed = report["coverage"]["routedFrameGas"]
            assert not routed["boundsConsumption"]
            assert set(routed["sufficient"]) == set(report["coverage"]["checkedFields"]["routedResult"])
            liquidity = report["coverage"]["liquidityFrameGas"]
            assert not liquidity["boundsConsumption"]
            assert set(liquidity["sufficient"]) == set(report["coverage"]["checkedFields"]["liquidityRun.success"])
            budgets = (quotes, swaps, routed, liquidity)
            assert len(caps) + sum(len(group["sufficient"]) for group in budgets) == 35
            assert report["coverage"]["sufficientGasForCalls"]
            history = report["coverage"]["storageHistory"]
            assert history["scope"] == "admissibleSequences"
            assert not history["execution"]["parentResultAssumed"] and history["execution"]["orderedReceipts"]
            funded = history["funded"]
            assert funded["lockedEntry"] == 120 and funded["invalidABIOrNonpayableValue"] > 120
            assert len(funded["admitted"]) == 35 and len(funded["staticAdmitted"]) == 12
            assert all(funded["admitted"][sig] == gas for group in budgets
                       for sig, gas in group["sufficient"].items())
            routes = report["coverage"]["routedGuardFailures"]
            assert routes["rollback"] == "meteredParentFrame"
            factory = routes["factoryRefusals"]
            assert factory["requires"] == ["gasToStaticCall", "completedChildIfLaunched"]
            assert factory["reasons"] == ["depthLimit", "revert", "exception", "empty", "short", "dirtyAddress"]
            expected = {name for name in report["coverage"]["checkedFields"]["routedResult"]
                        if name.startswith("tokenToToken")}
            assert len(expected) == 4 and set(factory["signatures"]) == expected
            signatures = routes["bySignature"]
            assert set(signatures) == set(report["coverage"]["checkedFields"]["routedResult"])
            assert len(signatures) == 8
            first_read = routes["firstPriceReadRefusals"]
            assert first_read["requires"] == factory["requires"]
            assert first_read["reasons"] == factory["reasons"][:-1]
            assert first_read["bySignature"] == {
                name: "balanceOf" if "Input" in name else "getEthToTokenOutputPrice" for name in signatures}
            second_read = routes["secondPriceReadRefusals"]
            assert second_read["bySignature"] == {name: "balanceOf" for name in signatures if "Output" in name}
            assert second_read["requires"] == ["decodedPeerQuote", "gasToStaticCall", "completedChild"]
            assert second_read["reasons"] == ["revert", "exception", "empty", "short"]
            prices = routes["priceFailures"]
            assert prices["bySignature"] == {
                name: "input" if "Input" in name else "output" for name in signatures}
            assert prices["requires"] == ["gasToStaticCall", "decodedPricingReads"]
            assert prices["reasons"] == ["invalidReserves", "arithmeticOverflow"]
            limit_failures = routes["priceLimitFailures"]
            assert limit_failures["requires"] == ["decodedPricingReads", "successfulPrice"]
            assert limit_failures["bySignature"] == {
                name: ["price >= arg[2]"] if "Input" in name else ["price <= arg[1]", "peerQuote <= arg[2]"]
                for name in signatures}
            classified = report["coverage"]["storageHistory"]["classifiedReverts"]
            quotes = report["coverage"]["checkedFields"]["quotes.observed"]
            direct = report["coverage"]["checkedFields"]["swap"]
            liquidity = report["coverage"]["checkedFields"]["liquidityRun.success"]
            assert "receive()" in direct
            assert len(classified["signatures"]) == 35
            assert set(classified["signatures"]) == {*getters, *updates, *direct, *liquidity, *signatures, *quotes}
            assert set(classified["reentry"]["blocked"]) == {*getters, *updates, *direct, *liquidity, *signatures}
            assert classified["reentry"]["sameEntryLedger"] == quotes
            assert report["coverage"]["storageHistory"]["successfulCalls"]["reentry"] == classified["reentry"]
            all_exits = report["coverage"]["storageHistory"]["allExitReentry"]
            assert all_exits["calldata"] == "arbitrary"
            assert all_exits["reentry"] == classified["reentry"]
            assert set(all_exits["signatures"]) == set(classified["signatures"])
            assert classified["calldata"] == "arbitrary"
            assert classified["requires"] == ["separateKeys"]
            assert classified["locked"] == "gateRefusal"
            assert classified["unlocked"] == "sourceFailureWithObservedCallTree"
            reverts = routes["completedReverts"]
            assert len(reverts["signatures"]) == 8 and set(reverts["signatures"]) == set(signatures)
            assert reverts["requires"] == ["admittedUnlockedWritableFrame", "matchingStorage"]
            assert reverts["proves"] == ["emptyRevertData", "restoredJournal", "sourceFailure",
                                          "exactReplyConsumption", "observedCallTree", "unchangedSourceState"]
            assert routes["collectionFailures"] == {
                "bySignature": dict.fromkeys(signatures, "transferFrom"),
                "requires": ["successfulPrice", "passedLimits", "gasToCall", "completedChild"],
                "reasons": ["revert", "exception", "empty", "short", "false", "dirtyBool"]}
            assert routes["peerPaymentFailures"] == {
                "bySignature": {name: "ethToTokenTransferInput" if "Input" in name else "ethToTokenTransferOutput"
                                for name in signatures},
                "requires": ["successfulPrice", "passedLimits", "fundedTransferFromTrue",
                             "gasToCall", "completedChildIfLaunched"],
                "reasons": ["localRefusal", "revert", "exception", "empty", "short"]}
            for signature, row in signatures.items():
                lookup = signature.startswith("tokenToToken")
                assert row["stage"] == ("afterFactory" if lookup else "afterLock")
                deadline = "arg[3] > block.timestamp" if "Output" in signature else "arg[3] >= block.timestamp"
                assert {deadline, "peer != self", "peer != 0", "arg[0] > 0"} <= set(row["conditions"])
                if signature.startswith("tokenToTokenSwapInput"):
                    assert "arg[4] != 0" in report["coverage"]["earlyRequirements"][signature]
                    assert "arg[4] != 0" not in row["conditions"]
            assert not report["coverage"]["completeFailureCoverage"]
            assert market.read(folder, market.SOURCES) == changed
            assert set(report["sha256"]) == market.FILES
            assert report["sha256"] == {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                        for p in folder.iterdir()}
            assert checked is None or checked == report
            checked = report
            print(command, "market-slices with three edited sources", flush=True)


if __name__ == "__main__":
    main()
