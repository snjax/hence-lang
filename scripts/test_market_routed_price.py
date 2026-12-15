"""Certify both route prices across layouts, checking source and byte mutations."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_routed_price as price
import market_quotes
import market_replay as replay


def controls(code, labels):
    ri, ro = labels["riReserve"], labels["roReserve"]
    checks = []
    for pc, old, new in (
        (ri+3, labels["riPrice"] % 256, labels["roPrice"] % 256),
        (ri+5, 4, 36),       # argument offset
        (ri+7, 0x47, 0x34),  # balance
        (ri+9, 0x51, 0x50),  # reserve word
        (ri+12, labels["priceInput"] % 256, labels["priceOutput"] % 256),
        (ro+3, labels["roPrice"] % 256, labels["riPrice"] % 256),
        (ro+4, 0x81, 0x80),  # peer reply
        (ro+8, 0x80, 0x81),  # reserve guard operand
        (ro+9, 0x15, 0x19),  # ISZERO
        (ro+11, labels["reject"], 0),
        (ro+12, 0x57, 0x56),
        (ro+15, labels["priceOutput"] % 256, labels["priceInput"] % 256),
    ):
        assert code[pc] == old and old != new
        checks.append(f"""example : IR.Auto.ServiceRoutedPrice.check (code.set {pc} {new})
    (IR.GatedBucket.rejectPC plan) {price.params(labels)} {labels['priceInput']} {labels['priceOutput']} quotes =
    false := by native_decide""")
    return "\n".join(checks)


def check(source, plan, code, labels, *, mutations=False):
    text = "\n".join([f"import {price.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels), price.generate(plan, code, labels),
                      controls(code, labels) if mutations else "",
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {price.claim(labels)} := routedPrice
end FormalEVM.Request
"""])
    proof = auto_trust.instrument(text, "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(proof))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"routedPrice", "prices", "dispatch", "decoding"} <= native


def main():
    replay.lake_build.build(price.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = (source.replace("tokenToEthSwapOutput", "exitExactly")
               .replace("tokenToExchangeTransferOutput", "acquireFor")
               .replace("bought > 0 && maxEth > 0", "maxEth > 0"))
    # Keep the independent receive path unchanged when modifying ethInput.
    lo, hi = source.index("  transition ethInput("), source.index("  receive()")
    receive = source[lo:hi].replace("ethInput(", "withValue(")
    independent = source[:lo] + receive + source[lo:].replace(
        "msg.value > 0 && minTokens > 0", "minTokens > 0")
    invalid = [
        independent.replace("ethInput(1, block.timestamp", "withValue(1, block.timestamp"),
        source.replace("tokens > 0 && msg.value > 0", "msg.value > 0"),
        source.replace("sold > 0 && minEth > 0", "minEth > 0"),
        source.replace("deadline >= block.timestamp && eth > 0", "deadline >= block.timestamp"),
        source.replace("sold > 0 && minTokens > 0", "minTokens > 0"),
    ]
    base, variant, *errors = replay.market.trade_plans([source, changed, *invalid])
    for name, error in zip(("ethToTokenSwapInput", "ethToTokenSwapOutput", "tokenToEthSwapInput",
                            "tokenToEthSwapOutput", "tokenToTokenSwapInput"), errors, strict=True):
        assert error == f"missing positive price amount in {name}", (name, error)
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "acquireFor" in labels
    assert all(at[key] != labels[key] for key in ("priceExit", "riReserve", "roReserve", "riPrice", "roPrice"))
    check(changed, variant, code, labels, mutations=True)
    check(source, base, original, at)
    print("Certified both routed prices on two layouts, rejected five missing guards and twelve byte changes")


if __name__ == "__main__":
    main()
