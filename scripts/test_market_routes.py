"""Regenerate route proofs on new guard schedules and changed EVM paths."""
import re
import subprocess

import market_replay as replay
import market_routes as routes


def certificate(source, plan, code, labels):
    text = "\n".join([f"import {routes.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      routes.generate(plan, code, labels, replay.OPS, replay.entry_steps),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {routes.claim(labels, execution=True)} := routed.execution
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def variant(source):
    source = source.replace("let target = findExchange(asset)",
                            "require asset != zero\n    let target = findExchange(asset)", 1)
    source = source.replace("require recipient != self\n    return routeOutput",
                            "require recipient != zero\n    return routeOutput")
    source = source.replace("require target != self && target != zero", "require target != zero")
    source = source.replace("deadline >= block.timestamp && bought > 0 && maxEth > 0",
                            "deadline > block.timestamp && bought > 0 && maxEth > 0")
    source = source.replace("require sold <= maxTokens && eth <= maxEth",
                            "require eth < maxEth && sold <= maxTokens && sold < maxTokens")
    return source.replace("tokenToExchangeSwapInput", "payThrough")


def reordered(source):
    # A single registry route spells the same pure predicates differently.
    start = source.index("  transition routeOutput(")
    end = source.index("  external tokenToTokenSwapInput(")
    alt = source[start:end].replace("routeOutput(", "boundedOutput(")
    alt = alt.replace("deadline > block.timestamp && bought > 0 && maxEth > 0",
                      "maxEth > 0 && bought > 0 && deadline > block.timestamp && bought > 0")
    alt = alt.replace("eth < maxEth && sold <= maxTokens && sold < maxTokens",
                      "sold < maxTokens && eth < maxEth && eth < maxEth && sold <= maxTokens")
    text = source[:end] + alt + source[end:]
    return text.replace("return routeOutput(bought, maxTokens, maxEth, deadline, recipient, target)",
                        "return boundedOutput(bought, maxTokens, maxEth, deadline, recipient, target)", 1)


def split_routes(source):
    """Tighten the deadline for just one of the four alternatives per direction."""
    lookup = "let target = findExchange(asset)"
    direct = "require recipient != self\n    return routeOutput"
    strict = "require deadline > block.timestamp"
    assert lookup in source and direct in source
    return source.replace(lookup, lookup + "\n    " + strict, 1).replace(
        direct, "require recipient != self\n    " + strict + "\n    return routeOutput", 1)


def split_limits(source):
    """Change the final limit in one method per direction, after external reads."""
    for side, end, method, before, after in [
        ("Input", "  transition routeOutput(", "tokenToTokenSwapInput",
         "eth >= minEth", "eth > minEth"),
        ("Output", "  external tokenToTokenSwapInput(", "tokenToExchangeTransferOutput",
         "sold <= maxTokens", "sold < maxTokens"),
    ]:
        route, strict = "route" + side, "strict" + side
        start = source.index("  transition " + route + "(")
        stop = source.index(end, start)
        original = source[start:stop]
        assert before in original
        body = original.replace(route + "(", strict + "(").replace(before, after)
        source = source[:stop] + body + source[stop:]
        call = source.index("return " + route + "(", source.index("  external " + method + "("))
        source = source[:call] + source[call:].replace(route + "(", strict + "(", 1)
    return source


def accepted(proof):
    try:
        report = replay.audit(replay.check(proof))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    return {item["name"].split(".")[2] for item in report["additional"]}


def rejected(proof, expected, *, mismatch=False):
    try:
        replay.check(proof)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error(?:\([^)]*\))?: ([^\n]+)", output)
        assert errors and not any("timeout" in msg for _, msg in errors), output
        lines = proof.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        assert failed == expected, (failed, expected, output)
        if mismatch:
            assert any(lines[int(n)-1].strip() == "parsed := by native_decide" and
                       "native_decide" in msg for n, msg in errors), output
    else:
        raise AssertionError(f"expected rejection in {sorted(expected)}")


def main():
    replay.lake_build.build(routes.MODULE, replay.MODULE, replay.BOOT)
    original = replay.DEFAULT.read_text()
    base = variant(original)
    source = reordered(base)
    # Repetition in the first emitted alternative must also be eliminated.
    repeated = base.replace("bought > 0 && maxEth > 0", "bought > 0 && bought > 0 && maxEth > 0")
    repeated = repeated.replace("require eth < maxEth", "require eth < maxEth && eth < maxEth")
    # Moving one condition before the registry call changes the observable
    # order. The other three alternatives still require it after lookup.
    early = source.replace("maxEth > 0 && bought > 0", "bought > 0").replace(
        "let target = findExchange(asset)\n    return boundedOutput",
        "require maxEth > 0\n    let target = findExchange(asset)\n    return boundedOutput")
    # Two equal but non-contiguous prefixes (one with and one without
    # lookup) plus a different one, exercising both jump and fallthrough.
    strict = "require deadline > block.timestamp"
    split = early.replace("let target = findExchange(asset)",
                          "let target = findExchange(asset)\n    " + strict, 1)
    split = split.replace("let target = findExchange(asset)\n    return routeInput",
                          "let target = findExchange(asset)\n    require asset != zero\n    return routeInput", 1)
    # The compiler hoists the recipient guard ahead of this deadline
    # inside one pure block. No other action may move across the lookup.
    split = split.replace("require recipient != self\n    return routeInput",
                          strict + "\n    require recipient != self\n    return routeInput", 1)
    # Distinct post-price checks should not force all four methods to change.
    # Also split a third group so a successful path can skip one comparison
    # before branching on the next.
    strict_limits = split_limits(split_routes(original))
    start = strict_limits.index("  transition routeOutput(")
    stop = strict_limits.index("  transition strictOutput(", start)
    quote = strict_limits[start:stop].replace("routeOutput(", "capQuote(").replace("eth <= maxEth", "eth < maxEth")
    limit_source = (strict_limits[:stop] + quote + strict_limits[stop:]).replace(
        "return routeOutput(", "return capQuote(", 1)
    # Renaming the strict peer method also exercises short selectors.
    alt = "narrow6"
    limit_source = limit_source.replace("tokenToExchangeTransferOutput", alt)
    historical, normal, duplicates, plan, split_plan, limit_plan, *others = replay.market.trade_plans([
        original, base, repeated, source, split, limit_source,
        source.replace("sold < maxTokens && eth", "sold < maxEth && eth"),
        source.replace("sold < maxTokens && eth", "eth < maxTokens && eth"),
        source.replace("sold < maxTokens && eth", "sold <= maxTokens && eth")])
    historical_code, _, _ = replay.market.link_runtime(historical)
    assert historical_code.hex() == (replay.ROOT / "backend/market.runtime.hex").read_text().strip()
    # A different operand, argument or comparator also requires separate code.
    for other in others:
        _, labels, _ = replay.market.link_runtime(other)
        assert labels["tokenToTokenTransferOutput.limits"] != labels["tokenToExchangeTransferOutput.limits"]
    code, at, mode = replay.market.link_runtime(plan)
    assert (code, at, mode) == replay.market.link_runtime(normal) == replay.market.link_runtime(duplicates)
    proof = certificate(source, plan, code, at)
    assert "theorem peerTests2 :" in proof and "theorem routedLimit2 :" in proof
    names = accepted(proof)
    assert {"routed", "peerTests0_block0", "peerTests1_block0", "decoding"} <= names
    assert {"reserveHop_bytes", "routedLimit0_block0", "routedLimit1_block0"} <= names
    assert not {"peerTests2_block0", "routedLimit2_block0"} & names
    assert {f"hop{i}_{part}" for i in range(8) for part in ["gate", "jump"]} <= names

    # Moving a guard across the factory call changes the observable trace.
    pre = "require asset != zero\n    let target = findExchange(asset)"
    crossed = source.replace(pre, "let target = findExchange(asset)\n    require asset != zero")
    assert crossed != source
    rejected(certificate(crossed, plan, code, at), {"decoding", "routed"}, mismatch=True)

    # Decode fresh byte paths. Wrong destinations are still valid JUMPDESTs,
    # and the wrong guard still checks a perfectly valid ABI argument.
    bad = bytearray(code)
    first = at["acquire_tokenToTokenSwapInput"]
    direct = at["acquire_payThrough"]
    assert bad[first+8] == 0x61 and bad[direct+4] == 0x61
    bad[first+9:first+11] = at["query"].to_bytes(2, "big")
    bad[direct+5:direct+7] = at["routeOutput"].to_bytes(2, "big")
    key = at["acquire_tokenToExchangeTransferOutput"] + 1
    assert bad[key] == 1
    bad[key] = 2
    offset = at["routeInput"] + 4
    assert bad[offset] == 4
    bad[offset] = 36
    pred = at["routeOutputPricing"] - 6
    assert bad[pred] == 0x11
    bad[pred] = 0x10
    cmp = at["riPrice"] + 5
    argument = at["roPrice"] + 3
    jump = at["routeInputPricing"]
    assert (bad[cmp], bad[argument], bad[jump]) == (0x11, 68, 0x61)
    bad[cmp] = 0x10
    bad[argument] = 36
    bad[jump+1:jump+3] = at["roReserve"].to_bytes(2, "big")
    # Keep the generated plan but invalidate the source-side price test.
    mismatch = source.replace("require eth < maxEth", "require eth <= maxEth")
    assert mismatch != source
    proof = certificate(mismatch, plan, bytes(bad), at)
    keys = {row["name"]: f"hop{i}" for i, row in enumerate(plan["routes"])}
    expected = {"reserveHop", "routedLimit0", "routedLimit1", "routedLimit2", "routed",
                "peerTests0", "peerTests1", "peerTests2", keys["tokenToTokenSwapInput"] + "_entry",
                keys["payThrough"] + "_entry", keys["tokenToExchangeTransferOutput"] + "_gate"}
    rejected(proof, expected, mismatch=True)

    code, at, _ = replay.market.link_runtime(split_plan)
    first = "tokenToTokenSwapInput"
    assert at[first + ".peer"] == at["tokenToExchangeTransferInput.peer"]
    assert at[first + ".peer"] < at["tokenToTokenTransferInput.peer"] < at["routeInput"]
    assert "tokenToTokenTransferOutput.peer" not in at
    assert at["tokenToTokenSwapOutput.peer"] < at["routeOutput"]
    accepted(certificate(split, split_plan, code, at))
    # Jump to a valid common block, bypassing only the stricter expiry.
    bad = bytearray(code)
    pc = at["acquire_" + first] + 4
    assert bad[pc:pc+3] == b"\x61" + at[first + ".peer"].to_bytes(2, "big")
    bad[pc+1:pc+3] = at["routeInput"].to_bytes(2, "big")
    index = next(i for i, hop in enumerate(split_plan["routes"]) if hop["name"] == first)
    rejected(certificate(split, split_plan, bytes(bad), at), {f"hop{index}_entry"})
    code, at, _ = replay.market.link_runtime(limit_plan)
    assert replay.market.entries(limit_plan)[alt][0] == 0x00066E0B
    assert b"\x62\x06\x6e\x0b" in code[at["roPrice"]:at[alt + ".selected"]]
    same = "tokenToTokenTransferOutput"
    assert at[same + ".limits"] == at["tokenToExchangeSwapOutput.limits"]
    assert len({at[row["name"] + ".limits"] for row in limit_plan["routes"]}) == 5
    names = accepted(certificate(limit_source, limit_plan, code, at))
    assert {f"hop{i}_select" for i in range(8)} <= names

    # Change the immediate selector and redirect another successful branch
    # to the inclusive limit. Each rewrite is a valid EVM path in isolation.
    bad = bytearray(code)
    selector = replay.market.entries(limit_plan)[first][0].to_bytes(4, "big")
    pos = bad.index(selector, at["riPrice"], at[first + ".selected"])
    bad[pos] ^= 1
    pc = at[alt + ".selected"] - 3
    assert bad[pc:pc+2] == at[alt + ".limits"].to_bytes(2, "big")
    bad[pc:pc+2] = at[same + ".limits"].to_bytes(2, "big")
    keys = {row["name"]: f"hop{i}" for i, row in enumerate(limit_plan["routes"])}
    rejected(certificate(limit_source, limit_plan, bytes(bad), at),
             {keys[first] + "_priced", keys[alt] + "_priced"})
    print("Verified eight routed methods with distinct guards and limits, rejected mismatched DSL, selectors and targets")


if __name__ == "__main__":
    main()
