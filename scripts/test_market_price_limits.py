"""Check direct trade limits against fresh linked images, including altered ones."""
import re
import subprocess
from unittest.mock import patch

import auto_trust
import market_price_inputs as inputs
import market_price_limits as limits
import market_quotes
import market_replay as replay
import market_reserve
import segments


def certificate(source, plan, code, labels):
    parts = [f"import {limits.MODULE}", replay.prelude(source, plan, code, labels),
             replay.admission(plan, labels), replay.decoding(plan, code, labels)]
    parts.extend(module.generate(plan, code, labels)
                 for module in (market_quotes, market_reserve, inputs, limits))
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {limits.claim(labels)} := priceLimits
end FormalEVM.Request
""")
    return auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]


def check(source, plan, code, labels, *, malformed=False):
    text = certificate(source, plan, code, labels)
    try:
        result = replay.check(text)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        if not malformed:
            raise AssertionError(out) from err
        assert "timeout" not in out.lower() and "maximum recursion depth" not in out.lower(), out
        locations = re.findall(r"Settlement\.lean:(\d+):\d+: error:", out)
        lines = text.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n in locations}
        assert failed == {"priceLimits"} and "error:" in out, out
        return
    assert not malformed, "accepted a changed trade limit or payout stack"
    report = replay.audit(result)
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"priceLimits", "priceInputs", "reserves", "prices", "dispatch", "decoding"} <= native


def main():
    replay.lake_build.build(limits.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    check(source, base, original, at)

    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert all(labels[key] != at[key] for key in
               ("eiPrice", "eoPrice", "tiPrice", "toPrice", "payToken", "payEth", "refundExcess"))
    check(changed, variant, code, labels)

    # Re-lift the modified bytes so that all local Storage.Plain witnesses
    # still succeed. Only their composition with the required limits fails.
    rows = {name: (start, end) for name, start, end, *_ in limits.fragments(code, labels)}
    for path, old, new in (("tiPrice0", 0x11, 0x10),  # opposite minimum check
                           ("eoPrice2", 0x03, 0x01),  # add instead of refunding the difference
                           ("eiPrice1", 0x34, 0x33)):  # caller instead of amount paid
        start, end = rows[path]
        pc, = [p for p in segments.boundaries(code) if start <= p < end and code[p] == old]
        check(changed, variant, code[:pc] + bytes([new]) + code[pc + 1:], labels, malformed=True)
    print("Market direct limits passed on two layouts and refused three re-lifted mutations")


if __name__ == "__main__":
    main()
