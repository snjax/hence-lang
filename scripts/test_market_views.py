"""Replay all local Market getters at their linked PCs and reject altered continuations."""
import re
import subprocess
from unittest.mock import patch

import auto_trust
import market_replay as replay
import market_views
import segments


def certificate(source, plan, code, labels):
    text = "\n".join([f"import {market_views.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_views.views(plan, code, labels), f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {market_views.claim(labels)} := views
end FormalEVM.Request
"""])
    return auto_trust.instrument(text, "native", ("Candidate",))[0]


def accepted(text):
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"views", "getterReturn", "dispatch", "decoding"} <= native
    assert {name + "Read" for name in market_views.GETTERS} <= native
    regions = {row["name"].split(".")[2] for row in report["additional"]
               if "IR.Region.sees" in row["claim"]}
    assert {name + suffix for name in market_views.GETTERS for suffix in ("Slot", "Send")} <= regions


def rejected(text, names):
    try:
        replay.check(text)
    except subprocess.CalledProcessError as err:
        out = err.stdout + err.stderr
        lines = text.splitlines()
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error:", out)
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n in errors}
        assert failed == {name + "Body" for name in names}, out
    else:
        raise AssertionError("accepted different storage keys or a changed metadata value")


def stale_regions():
    # Replay one unchanged proof on a fresh image and two substitutions.
    # Both failures must be in the byte binding, not the symbolic replay.
    body = bytes.fromhex("600480")
    proof = segments.segment("copy", 0, len(body), "", code=body, native_region=True)
    text = "import FormalEVM.IR.Dispatch\nimport FormalEVM.Proof.Blocks\nnamespace FormalEVM\nopen EVM\n"
    failures = []
    for key, image in [("Good", body), ("Literal", bytes.fromhex("600580")), ("Opcode", bytes.fromhex("600450"))]:
        text += f"namespace {key}\ndef code : Bytes := {list(image)}\n{proof}end {key}\n"
        if image != body:
            failures.append(text[:text.rindex("have facts : IR.Region.sees")].count("\n") + 1)
    try:
        replay.check(text + "end FormalEVM\n")
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
        assert len(errors) == 2 and sorted(int(n) for n, msg in errors
                                           if "Tactic `native_decide` evaluated" in msg) == failures, output
    else:
        raise AssertionError("accepted a stale opcode or PUSH argument")


def main():
    replay.lake_build.build(market_views.MODULE, replay.BOOT)
    stale_regions()
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToEthSwapOutput", "exitExactly").replace("addLiquidity", "supplyAssets")
    base, variant = replay.market.trade_plans([source, changed])
    reference, at, _ = replay.market.link_runtime(base)
    accepted(certificate(source, base, reference, at))

    # Also move the inherited block. Changing only the service declarations
    # can leave the router the same size, masking a hard-coded decoder PC.
    original = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        original(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        runtime, labels, _ = replay.market.link_runtime(variant)
    assert "exitExactly" in labels and "supplyAssets" in labels
    assert all(labels[name + ".body"] != at[name + ".body"] for name in market_views.GETTERS)
    accepted(certificate(changed, variant, runtime, labels))

    # All selector routes, cost of instructions, decoder bytes and narrowing
    # checks remain unchanged. Even a fresh proof over these bytes must fail.
    bad = bytearray(runtime)
    for pc, old, new in [(labels["total"]-1, 1, 2), (labels["owner"]+1, 2, 3),
                         (labels["limit"]-3, 161, 160), (labels["decimalsRead"]+3, 18, 17)]:
        assert bad[pc] == old
        bad[pc] = new
    rejected(certificate(changed, variant, bytes(bad), labels),
             ["totalSupply", "balanceOf", "allowance", "decimals"])
    print("Market: all eight local getter paths verified on both layouts, four altered bodies rejected")


if __name__ == "__main__":
    main()
