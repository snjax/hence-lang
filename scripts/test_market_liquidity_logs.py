"""Replay LP receipts, release and exact fees with relocated code and new indexing."""
import json
import subprocess
from unittest.mock import patch

import auto_trust
import market_liquidity_logs as logs
import market_replay as replay
import segments


def controls(code, labels, other, fees):
    issued, removed, done, reply = (labels[k] for k in ("issued", "removed", "done", "reply"))
    ops = list(segments.boundaries(code))

    def first(begin, *allowed):
        return next(pc for pc in ops if pc >= begin and code[pc] in allowed)

    # Locate the two event headers independently of the generated offsets.
    wrong = [issued + 1, issued + 2, removed + 1, removed + 2, removed + 3]
    for start in (issued, removed):
        pool = first(start, *range(0xa1, 0xa5))
        shares = first(pool + 1, 0xa3)
        wrong += [first(start, 0x7f) + 1, pool, first(pool + 1, 0x7f) + 1, shares,
                  first(pool + 1, 0x52), first(pool + 1, 0x33)]
    wrong += [first(issued, 0x56) - 1, first(removed, 0x35) - 1,  # done target and burn amount
              first(removed, 0x5d), first(done, 0x5d), first(reply, 0xf3)]
    clear = first(removed, 0x5d)
    store = first(clear, 0x52)
    wrong += [store, first(store + 1, 0x52) - 1, first(clear, 0xf3) - 2]  # both words and length
    if fees[0] != 3801:
        wrong += [first(issued, 0x52), first(removed, 0x91)]
    assert len(set(wrong)) == len(wrong)
    pairs = ", ".join(f"({pc}, {code[pc] ^ 1})" for pc in wrong)
    lp = replay.DEFAULT.with_name("LiquidityToken.fem").read_text().replace(
        "event Transfer(indexed address,", "event Transfer(address,")
    args = f"{issued} {removed} {done} {reply}"
    return f"""open IR.Auto.ServiceLiquidityLogs
def otherDSL := {json.dumps(other, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat
def otherLP := {json.dumps(lp, ensure_ascii=False)}.toUTF8.data.toList.map UInt8.toNat

def controlsOK : Bool :=
  let deps := DSL.Exchange.Full.imports
  let changed := {{deps with base := {{deps.base with base := some otherLP}}}}
  issueFee raw deps code {issued} == {fees[0]} &&
  removeFee raw deps code {removed} == {fees[1]} &&
  (DSL.Service.parse raw changed).isOk &&
  !check raw changed code {args} &&
  !check otherDSL deps code {args} &&
  ([{pairs}] : List (Nat × UInt8)).all fun (pc, byte) =>
    !check raw deps (code.set pc byte) {args}

theorem controls : controlsOK = true := by native_decide
""", len(wrong)


def check(source, plan, code, labels, other, fees):
    control, count = controls(code, labels, other, fees)
    parts = [f"import {logs.MODULE}", replay.prelude(source, plan, code, labels),
             logs.generate(plan, code, labels), control]
    parts.append(f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {logs.claim(labels)} ∧ controlsOK = true := ⟨liquidityLogs, controls⟩
end FormalEVM.Request
""")
    text = auto_trust.instrument("\n".join(parts), "native", ("Candidate",))[0]
    try:
        report = replay.audit(replay.check(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    native = {item["name"].split(".")[2] for item in report["additional"]}
    assert {"liquidityLogs", "controls"} <= native
    return count


def main():
    replay.lake_build.build(logs.MODULE, replay.MODULE, replay.ROUTER, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace(
        "event AddLiquidity(indexed address, indexed Nat, indexed Nat)",
        "event AddLiquidity(address, Nat, Nat)").replace(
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
    assert all(labels[key] != at[key] for key in ("issued", "removed", "done", "reply"))
    count = check(source, base, original, at, changed, (3801, 3790))
    count += check(changed, variant, code, labels, source, (3462, 3683))
    print(f"Market LP receipts passed in two layouts with {count} byte and four DSL mismatches rejected")


if __name__ == "__main__":
    main()
