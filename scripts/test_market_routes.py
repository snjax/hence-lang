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


def main():
    replay.lake_build.build(routes.MODULE, replay.MODULE, replay.BOOT)
    base = variant(replay.DEFAULT.read_text())
    source = reordered(base)
    # Repetition in the first emitted alternative must also be eliminated.
    repeated = base.replace("bought > 0 && maxEth > 0", "bought > 0 && bought > 0 && maxEth > 0")
    repeated = repeated.replace("require eth < maxEth", "require eth < maxEth && eth < maxEth")
    # Change the argument, price/quote slot, comparison, or side of the registry call.
    early = source.replace("maxEth > 0 && bought > 0", "bought > 0").replace(
        "let target = findExchange(asset)\n    return boundedOutput",
        "require maxEth > 0\n    let target = findExchange(asset)\n    return boundedOutput")
    normal, duplicates, plan, *wrong = replay.market.trade_plans([
        base, repeated, source,
        source.replace("sold < maxTokens && eth", "sold < maxEth && eth"),
        source.replace("sold < maxTokens && eth", "eth < maxTokens && eth"),
        source.replace("sold < maxTokens && eth", "sold <= maxTokens && eth"), early])
    for other in wrong:
        try:
            replay.market.link_runtime(other)
        except ValueError as err:
            assert str(err) == "inconsistent guards sharing routeOutput", err
        else:
            raise AssertionError("shared incompatible route conditions")
    code, at, mode = replay.market.link_runtime(plan)
    assert (code, at, mode) == replay.market.link_runtime(normal) == replay.market.link_runtime(duplicates)
    proof = certificate(source, plan, code, at)
    assert "theorem peerTests2 :" in proof and "theorem routedLimit2 :" in proof
    try:
        report = replay.audit(replay.check(proof))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    names = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"routed", "peerTests0_block0", "peerTests1_block0", "decoding"} <= names
    assert {"reserveHop_bytes", "routedLimit0_block0", "routedLimit1_block0"} <= names
    assert not {"peerTests2_block0", "routedLimit2_block0"} & names
    assert {f"hop{i}_{part}" for i in range(8) for part in ["gate", "jump"]} <= names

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
    try:
        replay.check(proof)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
        assert errors and not any("timeout" in msg for _, msg in errors), output
        lines = proof.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        keys = {row["name"]: f"hop{i}" for i, row in enumerate(plan["routes"])}
        expected = {"reserveHop", "routedLimit0", "routedLimit1", "routedLimit2", "routed",
                    "peerTests0", "peerTests1", "peerTests2", keys["tokenToTokenSwapInput"] + "_entry",
                    keys["payThrough"] + "_entry", keys["tokenToExchangeTransferOutput"] + "_gate"}
        assert failed == expected, (failed, expected, output)
        assert any(lines[int(n)-1].strip() == "parsed := by native_decide" and
                   "native_decide" in msg for n, msg in errors), output
    else:
        raise AssertionError("accepted inconsistent read, gate, jump or price requirements")
    print("Verified eight routed entries and shared checks in different orders, rejected incompatible DSL and bytecode")


if __name__ == "__main__":
    main()
