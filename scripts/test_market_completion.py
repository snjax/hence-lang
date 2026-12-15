"""Check purchase receipts, exact event fees and release across two linked layouts."""
import json
import subprocess
from unittest.mock import patch

import auto_trust
import market_completion as completion
import market_replay as replay
import segments


def controls(code, labels, other, fees):
    token, eth, done, reply = (labels[k] for k in ("tokenPaid", "ethPaid", "done", "reply"))
    ops = list(segments.boundaries(code))

    def first(begin, *allowed):
        return next(pc for pc in ops if pc >= begin and code[pc] in allowed)

    wrong = [
        token + 1, eth + 1,  # field order and caller
        first(token, 0x7f) + 1, first(eth, 0x7f) + 1,  # signature topics
        first(token, *range(0xa1, 0xa5)), first(eth, *range(0xa1, 0xa5)),
        first(token, 0x36), first(token, 0x57),  # receive branch
        first(token, 0x5d), first(token, 0x00),  # silent release and stop
        first(eth, 0x56), first(done, 0x5d), first(done, 0x56) - 1,
        first(reply, 0x52), first(reply, 0xf3),
    ]
    if fees[0] != 1882:
        wrong += [first(token, 0x52), first(eth, 0x91)]
    assert len(set(wrong)) == len(wrong)
    pairs = ", ".join(f"({pc}, {code[pc] ^ 1})" for pc in wrong)
    return f"""open IR.Auto.ServiceCompletion IR.Auto.ServiceEmit

def otherDSL := {json.dumps(other, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat

def controlsOK : Bool :=
  let deps := DSL.Exchange.Full.imports
  (block code ({token}+3) (event raw deps "TokenPurchase")).fee == {fees[0]} &&
  (block code ({eth}+2) (event raw deps "EthPurchase")).fee == {fees[1]} &&
  !check otherDSL deps code {token} {eth} {done} {reply} &&
  ([{pairs}] : List (Nat × UInt8)).all fun (pc, byte) =>
    !check raw deps (code.set pc byte) {token} {eth} {done} {reply}

theorem controls : controlsOK = true := by native_decide
"""


def check(source, plan, code, labels, other, fees):
    parts = [f"import {completion.MODULE}", replay.prelude(source, plan, code, labels),
             completion.generate(plan, code, labels), controls(code, labels, other, fees)]
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {completion.claim(labels)} ∧ controlsOK = true := ⟨completion, controls⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"completion", "controls"} <= native


def main():
    replay.lake_build.build(completion.MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace(
        "event EthPurchase(indexed address, indexed Nat, indexed Nat)",
        "event EthPurchase(indexed address, indexed Nat, Nat)").replace(
        "event TokenPurchase(indexed address, indexed Nat, indexed Nat)",
        "event TokenPurchase(address, Nat, Nat)")
    base, variant = replay.market.trade_plans([source, changed])
    original, at, _ = replay.market.link_runtime(base)
    make_base = replay.market.exchange.base

    def shifted(emit, *args, **kwargs):
        emit("0 0 0")
        make_base(emit, *args, **kwargs)

    with patch.object(replay.market.exchange, "base", shifted):
        code, labels, _ = replay.market.link_runtime(variant)
    assert all(labels[key] != at[key] for key in ("tokenPaid", "ethPaid", "done", "reply"))
    # LOG4 with no data, then LOG1 with three data words and LOG3 with one word.
    check(source, base, original, at, changed, (1882, 1882))
    check(changed, variant, code, labels, source, (1543, 1775))
    print("Market receipts passed in two layouts with 32 code and two DSL mismatches rejected")


if __name__ == "__main__":
    main()
