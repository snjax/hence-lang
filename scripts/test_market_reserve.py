"""Check the four direct reserve continuations under relocation and byte mutations."""
import re
import subprocess
from unittest.mock import patch

import auto_trust
import market_quotes
import market_replay as replay
import market_reserve as reserve


MODULE = "FormalEVM.IR.Auto.ServiceReserveResult"


def certificate(source, plan, code, labels):
    views = market_quotes.claim(labels, execution=True).replace("ServiceQuotes.Execution", "ServiceQuotes.History")
    swaps = reserve.claim(labels).replace("ServiceReserve.Certificate", "ServiceReserve.History")
    text = "\n".join([f"import {MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels), reserve.generate(plan, code, labels),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {views} ∧ {swaps} := ⟨prices.execution.history, reserves.history⟩
end FormalEVM.Request
"""])
    return auto_trust.instrument(text, "native", ("Candidate",))[0]


def accepted(text):
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"reserves", "prices", "dispatch", "decoding"} <= native


def rejected(text):
    try:
        replay.check(text)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        locations = re.findall(r"Settlement\.lean:(\d+):\d+: error:", out)
        lines = text.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n in locations}
        assert failed == {"reserves"}, out
    else:
        raise AssertionError("accepted malformed reserve call")


def main():
    replay.lake_build.build(MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    try:
        reserve.generate(dict(base, direct=base["direct"][:-1]), original, at)
    except ValueError as error:
        assert "direct reserve path" in str(error)
    else:
        raise AssertionError("accepted incomplete direct plan")
    accepted(certificate(source, base, original, at))

    # Shift both the shared query and all of its direct callers.
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert labels["query"] != at["query"]
    assert all(labels[key] != at[key] for _, _, key in reserve.PATHS.values())
    accepted(certificate(changed, variant, code, labels))

    # Corrupt only the saved return PC to point at a different, valid
    # continuation. The proposed PC itself comes from these altered bytes.
    bad = bytearray(code)
    saved = labels["acquireEI"] + 5
    assert int.from_bytes(code[saved:saved + 2], "big") == labels["eiReserve"]
    bad[saved:saved + 2] = labels["eoReserve"].to_bytes(2, "big")
    rejected(certificate(changed, variant, bytes(bad), labels))
    print("Market view and swap histories passed on both layouts and refused a cross-route return")


if __name__ == "__main__":
    main()
