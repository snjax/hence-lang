"""Replay direct ETH payouts and check altered calls in two linked layouts."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_pay_eth as payment
import market_payout
import market_price_inputs
import market_price_limits
import market_quotes
import market_replay as replay
import market_reserve
import segments


def controls(code, labels):
    boundaries = list(segments.boundaries(code))

    def locate(start, stop, op):
        pc, = [pc for pc in boundaries if labels[start] <= pc < labels[stop] and code[pc] == op]
        return pc

    tag = locate("collect", "perform", 0x63) + 1
    ret = next(pc for pc in boundaries if pc > labels["sendEth"] and code[pc] == 0x61) + 2
    assert int.from_bytes(code[ret-1:ret+1], "big") == labels["ethPaid"]
    mutations = [
        (locate("payEth", "sendEth", 0x88), 0x87),  # wrong recipient
        (locate("sendEth", "ethPaid", 0x15), 0x50),  # ignore ETH failure
        (ret, code[ret] ^ 1),  # different continuation
        (locate("sendEth", "ethPaid", 0x81), 0x82),  # charge ETH amount
        (tag, code[tag] ^ 1),  # different ERC20 method
        (locate("collect", "perform", 0x30), 0x33),  # transfer to caller
    ]
    assert all(code[pc] != byte for pc, byte in mutations)
    pairs = ", ".join(f"({pc}, {byte})" for pc, byte in mutations)
    return f"""def rejectsAltered : Bool :=
  ([{pairs}] : List (Nat × UInt8)).all fun (pc, byte) =>
    !(IR.Auto.ServicePayEth.check (code.set pc byte) (IR.GatedBucket.rejectPC plan)
      {labels['payEth']} {labels['perform']} {labels['sendEth']} {labels['collect']} {labels['ethPaid']})
theorem controls : rejectsAltered = true := by native_decide
"""


def check(source, plan, code, labels):
    parts = [f"import {payment.MODULE}", f"import {market_payout.MODULE}",
             replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels)]
    parts.extend(module.generate(plan, code, labels)
                 for module in (market_quotes, market_reserve, market_price_inputs, market_price_limits,
                                market_payout, payment))
    parts.append(controls(code, labels))
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {payment.claim(labels)} ∧ rejectsAltered = true := ⟨payEth, controls⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"payEth", "controls", "payout", "priceLimits", "priceInputs",
            "reserves", "prices", "dispatch", "decoding"} <= native


def main():
    replay.lake_build.build(payment.MODULE, market_payout.MODULE, replay.MODULE,
                            replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert all(labels[key] != at[key] for key in
               ("payEth", "sendEth", "collect", "perform", "transferGas", "ethPaid"))
    check(source, base, original, at)
    check(changed, variant, code, labels)
    print("Market ETH payouts and token collections passed in two layouts with six negative controls each")


if __name__ == "__main__":
    main()
