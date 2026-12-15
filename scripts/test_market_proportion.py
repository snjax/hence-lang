"""Check both LP paths on relocated images and deliberately inconsistent operands."""
import subprocess

import market_proportion as lp
import market_quotes
import market_replay as replay


def proof(source, plan, code, labels):
    return "\n".join([f"import {lp.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      market_quotes.generate(plan, code, labels),
                      lp.generate(plan, code, labels, replay.OPS, replay.entry_steps),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {lp.claim(labels)} := lpPrice
end FormalEVM.Request
"""])


def check(source, plan, code, labels):
    text = proof(source, plan, code, labels)
    try:
        checked = replay.check(replay.auto_trust.instrument(text, "native", ("Candidate",))[0])
        report = replay.audit(checked)
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err
    names = {row["name"].split(".")[2] for row in report["additional"]}
    assert {"pairKernel", "addPriceBytes", "removePriceBytes", "lpPrice", "prices"} <= names


def main():
    replay.lake_build.build(lp.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = (source.replace("addLiquidity", "issueUnits").replace("removeLiquidity", "redeemUnits")
               .replace("amount <= maxTokens", "amount < maxTokens && amount <= maxTokens"))
    base, variant = replay.market.trade_plans([source, changed])
    code, at, _ = replay.market.link_runtime(base)
    image, labels, _ = replay.market.link_runtime(variant)
    assert at["removeReserved"] != labels["removeReserved"]
    check(changed, variant, image, labels)
    check(source, base, code, at)

    # Rebuild traces from the modified bytes. Both calls still jump into a
    # valid kernel. Their argument stacks must fail the independent goals.
    bad = bytearray(code)
    for pos, before, after in ((at["addReserved"]+5, 1, 2), (at["removeReserved"]+7, 4, 36)):
        assert bad[pos] == before
        bad[pos] = after
    text = proof(source, base, bytes(bad), at)
    try:
        replay.check(text)
    except subprocess.CalledProcessError as err:
        errors = err.stdout + err.stderr
        assert errors.count("error:") == 2 and "Type mismatch" in errors, errors
        line = next(i for i, row in enumerate(text.splitlines(), 1) if row.startswith("theorem removePriceBytes"))
        assert f"Settlement.lean:{line}:" in errors and "Tactic `native_decide` evaluated" in errors, errors
    else:
        raise AssertionError("accepted wrong rounding or wrong withdrawal amount")
    print("Verified LP pricing with two layouts. Rejected wrong rounding and ABI amount.")


if __name__ == "__main__":
    main()
