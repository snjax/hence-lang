"""Recheck LP guard and warm-slot paths on regenerated Market programs."""
import re
import subprocess

import market_liquidity_entry as lp
import market_replay as replay


def certificate(source, plan, code, labels):
    text = "\n".join([f"import {lp.MODULE}", replay.prelude(source, plan, code, labels),
                      replay.admission(plan, labels), replay.decoding(plan, code, labels),
                      lp.generate(plan, code, labels, replay.OPS, replay.entry_steps),
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {lp.claim(plan, labels)} := liquidityEntry
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def variant(source):
    return (source.replace("addLiquidity", "contribute")
                  .replace("removeLiquidity", "redeem")
                  .replace("msg.value >= 1000000000", "msg.value > 15")
                  .replace("deadline > block.timestamp && minEth > 0 && minTokens > 0 && shares > 0",
                           "deadline >= block.timestamp && minEth > 0 && shares > 0"))


def main():
    replay.lake_build.build(lp.MODULE, replay.MODULE, replay.BOOT)
    base = replay.DEFAULT.read_text()
    altered = variant(base)
    for source, plan in zip((base, altered), replay.market.trade_plans([base, altered]), strict=True):
        code, at, _ = replay.market.link_runtime(plan)
        try:
            report = replay.audit(replay.check(certificate(source, plan, code, at)))
        except subprocess.CalledProcessError as err:
            raise AssertionError(err.stdout + err.stderr) from err
        names = {item["name"].split(".")[2] for item in report["additional"]}
        assert {"liquidityEntry", "lpSource", "lpIssue_bytes", "lpBurn_bytes", "lpRegistered_bytes"} <= names

    # Regenerate the proof from the mutated image so each byte fact still
    # holds. These contradictions must be caught by independent path, lock
    # and source obligations rather than a stale blob equality.
    bad = bytearray(code)
    supply = at["contribute.body"] + 1
    assert bad[supply] == 1
    bad[supply] = 2
    amount = bad.index(bytes.fromhex("600435"), at["redeem.body"], at["acquireRemove"]) + 1
    bad[amount] = 68
    lock = at["acquireAdd"] + 1
    assert bad[lock] == 1
    bad[lock] = 2
    mismatch = altered.replace("msg.value > 15", "msg.value > 16")
    proof = certificate(mismatch, plan, bytes(bad), at)
    try:
        replay.check(proof)
    except subprocess.CalledProcessError as err:
        output = err.stdout + err.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", output)
        assert errors and not any("timeout" in msg for _, msg in errors), output
        lines = proof.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        assert failed == {"lpAddition", "lpRemoval", "lpSource", "liquidityEntry"}, (failed, output)
    else:
        raise AssertionError("accepted an altered LP slot, argument, lock or minimum")
    print("Verified LP entry to all three lock sites on two images and rejected four mutations")


if __name__ == "__main__":
    main()
