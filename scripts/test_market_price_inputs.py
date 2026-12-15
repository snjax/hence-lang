"""Check direct Market price setup, including receive, on relocated bytecode."""
import re
import subprocess
from unittest.mock import patch

import auto_trust
import market_price_inputs as price
import market_quotes
import market_replay as replay
import market_reserve as reserve


def certificate(source, plan, code, labels):
    text = "\n".join([f"import {price.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels), reserve.generate(plan, code, labels),
                      price.generate(plan, code, labels),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {price.claim(labels)} := priceInputs
end FormalEVM.Request
"""])
    return auto_trust.instrument(text, "native", ("Candidate",))[0]


def accepted(text):
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"priceInputs", "reserves", "prices", "dispatch", "decoding"} <= native


def rejected(text):
    try:
        replay.check(text)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        lines = text.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n in re.findall(r"Settlement\.lean:(\d+):\d+: error:", out)}
        assert failed == {"priceInputs"}, out
    else:
        raise AssertionError("accepted malformed direct price setup")


def main():
    replay.lake_build.build(price.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    accepted(certificate(source, base, original, at))
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    old = price.sites(original, at)
    new = price.sites(code, labels)
    assert len(new) == 4 and all(old[key][1] != resume for key, (_, resume) in new.items())
    accepted(certificate(changed, variant, code, labels))

    # Both target PCs are valid JUMPDESTs. The saved PC must be the
    # continuation of this route even when extracted from altered bytes.
    for pos, before, after in [
        (labels["eiReserve"] + 2, labels["eiPrice"].to_bytes(2, "big"), labels["eoPrice"].to_bytes(2, "big")),
        (labels["eiReserve"] + 4, b"\x34", b"\x33"),  # receive must take CALLVALUE
        (labels["tiReserve"] + 5, b"\x04", b"\x24"),  # amount, not limit
    ]:
        assert code[pos:pos+len(before)] == before
        bad = code[:pos] + after + code[pos+len(before):]
        rejected(certificate(changed, variant, bad, labels))
    print("Market price inputs checked on two layouts and rejected three independent mutations")


if __name__ == "__main__":
    main()
