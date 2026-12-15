"""Test two layouts and malformed versions of the linked external quote."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_peer_quote as peer
import market_quotes
import market_replay as replay


def image(plan):
    code, labels, _ = replay.market.link_runtime(plan)
    # Older emitters placed the label only on GAS. Recover the actual
    # selector site so the same harness works with either version.
    start = code.index(bytes.fromhex("6359e94862"), labels["routeOutput"], labels["peerQuote"])
    assert labels.setdefault("routeOutputPricing", start) == start
    return code, labels


def controls(code, labels):
    start, gas = labels["routeOutputPricing"], labels["peerQuote"]
    checks = []
    for pc, old, new in (
        (start+1, 0x59, 0x58),      # selector
        (start+11, 4, 36),          # argument offset
        (gas-1, 0x84, 0x83),        # peer address
        (gas+1, 0xfa, 0xf1),        # STATICCALL
        (gas+4, 32, 31),            # minimum return length
        (gas+12, 0x51, 0x54),       # load the actual reply
        (gas+15, labels["roReserve"] % 256, (labels["roReserve"]+1) % 256),
        (gas+19, labels["query"] % 256, (labels["query"]+1) % 256),
    ):
        assert code[pc] == old
        checks.append(f"""example : IR.Auto.ServicePeerQuote.check (code.set {pc} {new})
    {labels['query']} (IR.GatedBucket.rejectPC plan) {start} {gas} {labels['roReserve']} =
    false := by native_decide""")
    return "\n".join(checks)


def check(source, plan, code, labels, *, mutations=False):
    text = "\n".join([f"import {peer.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels), peer.generate(plan, code, labels),
                      controls(code, labels) if mutations else "",
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {peer.claim(labels)} := peerQuote
end FormalEVM.Request
"""])
    proof = auto_trust.instrument(text, "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(proof))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"peerQuote", "prices", "dispatch", "decoding"} <= native


def main():
    replay.lake_build.build(peer.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    original, at = image(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels = image(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert all(at[key] != labels[key] for key in ("routeOutputPricing", "query", "peerQuote", "roReserve"))
    check(changed, variant, code, labels, mutations=True)
    check(source, base, original, at)
    print("Checked the peer-to-balance calls on two layouts, rejected eight altered byte sequences")


if __name__ == "__main__":
    main()
