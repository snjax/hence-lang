"""Check two correlated LP calls, their continuations and the actual receipts."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_liquidity_logs as logs
import market_liquidity_pay as payment
import market_payout
import market_price_inputs
import market_price_limits
import market_quotes
import market_replay as replay
import market_reserve
import segments


def controls(code, labels):
    refund, payout, perform, removed, gas = (
        labels[k] for k in ("refundShares", "payout", "perform", "removed", "transferGas"))
    boundaries = list(segments.boundaries(code))

    def find(start, stop, op):
        pc, = [pc for pc in boundaries if start <= pc < stop and code[pc] == op]
        return pc

    # Use all three checkers on the same image. A change in the shared
    # subroutine or the final receipt need not change the bridge at all.
    ret = find(refund, removed, 0x33) - 1
    assert int.from_bytes(code[ret-1:ret+1], "big") == removed
    wrong = [refund, find(refund, removed, 0x15), ret, ret+1,  # CALL, status, return PC, caller
             find(refund, removed, 0x83), removed-2,  # copied token amount, jump to payout
             find(payout, labels["collect"], 0x63)+1,  # selector
             *(pc for pc in boundaries if payout <= pc < labels["collect"] and code[pc] == 0x52),
             labels["collect"]-2, perform+4, gas+1, gas+12,  # perform, SLOAD, CALL, bool check
             next(pc for pc in boundaries if pc >= removed and code[pc] == 0x5d)]  # unlock
    assert len(wrong) == len(set(wrong)) == 15
    pairs = ", ".join(f"({pc}, {code[pc] ^ 1})" for pc in wrong)
    return f"""def accepts (body : EVM.Bytes) : Bool :=
  let reject := IR.GatedBucket.rejectPC plan
  IR.Auto.ServiceLiquidityPay.check body reject {perform} {refund} {payout} {removed} &&
  IR.Auto.ServicePayout.check body reject {perform} {gas} &&
  IR.Auto.ServiceLiquidityLogs.check raw DSL.Exchange.Full.imports body
    {labels['issued']} {removed} {labels['done']} {labels['reply']}

def controlsOK : Bool :=
  accepts code && ([{pairs}] : List (Nat × UInt8)).all fun (pc, byte) =>
    !(accepts (code.set pc byte))
theorem controls : controlsOK = true := by native_decide
"""


def check(source, plan, code, labels):
    parts = [f"import {payment.MODULE}", f"import {market_payout.MODULE}",
             replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels)]
    parts.extend(module.generate(plan, code, labels)
                 for module in (market_quotes, market_reserve, market_price_inputs, market_price_limits,
                                market_payout, logs, payment))
    parts.append(controls(code, labels))
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {payment.claim(labels)} ∧ controlsOK = true := ⟨liquidityPay, controls⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"liquidityPay", "liquidityLogs", "payout", "controls"} <= native


def main():
    replay.lake_build.build(payment.MODULE, market_payout.MODULE, replay.MODULE,
                            replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("removeLiquidity", "withdrawShares").replace(
        "event RemoveLiquidity(indexed address, indexed Nat, indexed Nat)",
        "event RemoveLiquidity(indexed address, indexed Nat, Nat)")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "withdrawShares" in labels
    assert all(labels[key] != at[key] for key in ("payout", "perform", "transferGas", "refundShares", "removed"))
    check(source, base, original, at)
    check(changed, variant, code, labels)
    print("LP payouts and receipts passed in two layouts with 15 negative controls each")


if __name__ == "__main__":
    main()
