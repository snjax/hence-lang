"""Replay factory lookup from final bytes in two layouts, including negative controls."""
import subprocess
from unittest.mock import patch

import auto_trust
import market_find as registry
import market_replay as replay
import segments


def controls(code, labels):
    start, gas, inp, out = (labels[k] for k in ("find", "factoryGas", "routeInput", "routeOutput"))
    ops = list(segments.boundaries(code))

    def locate(op):
        pc, = [pc for pc in ops if start <= pc < gas + 22 and code[pc] == op]
        return pc

    selector = locate(0x63) + 1
    shift, = [pc + 1 for pc in ops if start < pc < gas and code[pc:pc+2] == b"\x60\x9f"]
    clean, = [pc + 1 for pc in ops if gas < pc < gas + 22 and code[pc:pc+2] == b"\x60\xa0"]
    mutations = [
        (selector, code[selector] ^ 1),  # different factory query
        (shift, 158),  # load a different storage key
        (locate(0xfa), 0xf1),  # replace STATICCALL
        (locate(0x10), 0x11),  # reverse the length check
        (clean, 161),  # accept a dirty address
        (locate(0x90), 0x91),  # swap with the recipient
        (locate(0x56), 0x00),  # no return
        (inp, 0x00), (out, 0x00),  # remove one destination
    ]
    assert all(code[pc] != byte for pc, byte in mutations)
    pairs = ", ".join(f"({pc}, {byte})" for pc, byte in mutations)
    return f"""def rejectsAltered : Bool :=
  ([{pairs}] : List (Nat × UInt8)).all fun (pc, byte) =>
    !(IR.Auto.ServiceFind.check (code.set pc byte) (IR.GatedBucket.rejectPC plan)
      {start} {gas} {inp} {out})
theorem controls : rejectsAltered = true := by native_decide
"""


def check(source, plan, code, labels):
    parts = [f"import {registry.MODULE}", replay.prelude(source, plan, code, labels),
             registry.generate(plan, code, labels), controls(code, labels)]
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {registry.claim(labels)} ∧ rejectsAltered = true := ⟨factoryLookup, controls⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"factoryLookup", "controls", "dispatch"} <= native


def main():
    replay.lake_build.build(registry.MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("tokenToTokenSwapInput", "bridgeInput").replace(
        "tokenToTokenSwapOutput", "bridgeOutput")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert "bridgeInput" in labels and "bridgeOutput" in labels
    assert all(labels[key] != at[key] for key in ("find", "factoryGas", "routeInput", "routeOutput"))
    check(source, base, original, at)
    check(changed, variant, code, labels)
    print("Market factory lookup passed in two layouts with nine negative controls each")


if __name__ == "__main__":
    main()
