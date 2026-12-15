"""Replay token and refund payments on two layouts and altered runtimes."""
import re
import subprocess
from unittest.mock import patch

import auto_trust
import market_payout as payout
import market_price_inputs
import market_price_limits
import market_quotes
import market_replay as replay
import market_reserve
import segments


def check(source, plan, code, labels):
    parts = [f"import {payout.MODULE}", replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels)]
    parts.extend(module.generate(plan, code, labels)
                 for module in (market_quotes, market_reserve, market_price_inputs,
                                market_price_limits, payout))
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {payout.claim(labels)} := payout
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"payout", "priceLimits", "priceInputs", "reserves", "prices", "dispatch", "decoding"} <= native


def continuation(source, plan, code, labels, *, valid=False):
    # Treat the price certificate as a parameter only in these isolated
    # tests. Re-lift each mutated byte sequence and require the error in
    # the final payout proof, not in decoding, pricing or a local segment.
    resume, = [row for row in market_price_limits.fragments(code, labels) if row[0] == "noRefund0"]
    text = "\n".join([f"import {payout.MODULE}", replay.prelude(source, plan, code, labels),
                      segments.segment(*resume, code=code),
                      # The isolated reference payout proof still checks
                      # .refund in a closed Targets value by native_decide.
                      f"""def directRules (_ : DSL.Exchange.Direction) (_ : DSL.Exchange.Exact) :
    IR.Auto.ServicePriceLimits.Rule := ⟨fun _ _ => false, 0⟩
variable (locks : IR.Auto.ServiceReserve.Sites)
  (priceSites : IR.Auto.ServicePriceInputs.Sites)
  (priceLimits : {market_price_limits.claim(labels)})""",
                      payout.generate(plan, code, labels).replace("theorem payout :",
                                                                 "include priceLimits in\ntheorem payout :"),
                      "end FormalEVM.Candidate"])
    try:
        replay.check(text)
    except subprocess.CalledProcessError as err:
        lines = text.splitlines()
        output = err.stdout + err.stderr
        assert not valid, output
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error:", output)
        failed = {next((line.split()[1] for line in reversed(lines[:int(n)])
                        if line.startswith("theorem ")), None)
                  for n in errors}
        assert failed == {"payout"}, output
        return
    assert valid, "accepted a changed payment"


def main():
    replay.lake_build.build(payout.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    check(source, base, original, at)

    helpers = replay.market.helpers

    def shifted(emit, selectors):
        emit("0 0 0")
        helpers(emit, selectors)

    with patch.object(replay.market, "helpers", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert all(labels[name] != at[name] for name in
               ("perform", "transferGas", "payout", "refundExcess", "payToken", "tokenPaid"))
    check(changed, variant, code, labels)

    continuation(changed, variant, code, labels, valid=True)
    rows = {name: (lo, hi) for name, lo, hi, _ in payout.fragments(code, labels)}
    lo, hi = rows["payoutJump"]
    recipient, = (pc for pc in segments.boundaries(code) if lo <= pc < hi and code[pc] == 0x84)
    for pc, old, new in (
        (recipient, 0x84, 0x83),                # wrong recipient with the same stack height
        (labels["payout"] + 2, 0xA9, 0xA8),    # transfer selector
        (labels["transferGas"] - 1, 0x54, 0x5C),  # TLOAD instead of SLOAD
        (labels["transferGas"] + 2, 0x15, 0x19),  # ignore CALL success
        (labels["refundExcess"] + 1, 0x15, 0x19),  # incorrect ETH failure test
    ):
        assert code[pc] == old
        continuation(changed, variant, code[:pc] + bytes([new]) + code[pc + 1:], labels)
    print("Market payouts checked on two linked images and rejected five independent mutations")


if __name__ == "__main__":
    main()
