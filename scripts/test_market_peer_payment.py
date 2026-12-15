"""Replay both paid peer calls, relocate them, and reject incorrect ABI or stack handling."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_peer_payment as peer
import market_quotes
import market_replay as replay


def controls(code, labels):
    left, right = labels["riCollected"], labels["roCollected"]
    a, b, dest = labels["peerInput"], labels["peerOutput"], labels["ethPaid"] % 256
    checks = []
    for pc, old, new in (
        (left+2, 0xad, 0x0b), (right+2, 0x0b, 0xad),    # overloads
        (left+12, 36, 4), (right+12, 4, 36),           # first ABI argument
        (left+18, 100, 68),                           # deadline
        (right+23, 0x83, 0x82),                       # recipient
        (a-2, 0x84, 0x85), (b-2, 0x85, 0x84),        # ETH sent
        (a-1, 0x86, 0x87), (b-1, 0x87, 0x86),        # peer
        (a+1, 0xf1, 0xfa),                            # CALL
        (b+4, 32, 31),                                # minimum reply length
        (a+9, labels["reject"], labels["reject"]+1),  # refusal
        (a+12, 0x51, 0x54),                           # returned amount
        (a+13, 0x90, 0x91), (b+12, 0x91, 0x90),      # final stack order
        (a+19, dest, dest ^ 1), (b+16, dest, dest ^ 1),
    ):
        assert code[pc] == old, (pc, code[pc], old)
        checks.append(f"""example : IR.Auto.ServicePeerPayment.checks (code.set {pc} {new})
    (IR.GatedBucket.rejectPC plan) {labels['ethPaid']} {peer.sites(labels)} =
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
theorem delivered : {peer.claim(labels)} := peerPayment
end FormalEVM.Request
"""])
    proof = auto_trust.instrument(text, "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(proof))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"peerPayment", "prices", "dispatch", "decoding"} <= native


def main():
    replay.lake_build.build(peer.MODULE, replay.MODULE, replay.BOOT)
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
    assert all(at[key] != labels[key] for key in
               ("riCollected", "roCollected", "peerInput", "peerOutput", "ethPaid"))
    check(changed, variant, code, labels, mutations=True)
    check(source, base, original, at)
    print("Checked both paid calls on two layouts, rejected eighteen altered byte sequences")


if __name__ == "__main__":
    main()
