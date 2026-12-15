"""Direct guard proofs must follow changed predicates and reject inconsistent bytes."""
import re
import subprocess

import market_replay as replay
from test_market_reserve import accepted


def certificate(source, plan, code, at):
    generated = replay.market_trades.generate(plan, code, at, replay.OPS, replay.entry_steps)
    text = "\n".join([f"import {replay.market_trades.MODULE}", replay.prelude(source, plan, code, at),
                      replay.admission(plan, at), replay.decoding(plan, code, at),
                      replay.market_quotes.generate(plan, code, at),
                      replay.market_reserve.generate(plan, code, at), generated,
                      f"""end FormalEVM.Candidate
namespace FormalEVM.Request
open Candidate
theorem delivered : {replay.market_trades.claim(at, execution=True)} := direct.execution
end FormalEVM.Request
"""])
    return replay.auto_trust.instrument(text, "native", ("Candidate",))[0]


def permuted(source):
    """Inline only the transfer alternatives, leaving swap and receive untouched."""
    for name, original, replacement in [
        ("ethInput", "deadline >= block.timestamp && msg.value > 0 && minTokens > 0",
         "minTokens > 0 && deadline >= block.timestamp && msg.value > 0"),
        ("ethOutput", "deadline >= block.timestamp && tokens > 0 && msg.value > 0",
         "tokens > 0 && msg.value > 0 && deadline >= block.timestamp"),
    ]:
        start = source.index("\n", source.index(f"  transition {name}(")) + 1
        body = source[start:source.index("\n  }", start)]
        ret = source.index(f"    return {name}(")
        source = source[:ret] + body.replace(original, replacement) + source[source.index("\n", ret):]
    ret = "return tokenInput(sold, minEth, deadline, recipient)"
    return source.replace(ret, f"require sold > 0\n    {ret}")


def main():
    replay.lake_build.build(replay.market_trades.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("deadline >= block.timestamp && eth > 0",
                             "maxTokens > 0 && deadline > block.timestamp && eth > 0", 1)
    changed = changed.replace("recipient != self && recipient != zero",
                              "recipient != zero && recipient != self", 1)
    variant = permuted(changed)
    missing = variant.replace("minTokens > 0 && deadline >=", "deadline >=", 1)
    reference, plan, invalid = replay.market.trade_plans([changed, variant, missing])
    assert all(plan["direct"][i] != reference["direct"][i] for i in (1, 3, 5))
    assert plan["direct"][5]["guards"].count(["positive", 0]) == 2
    code, at, mode = replay.market.link_runtime(plan)
    assert (code, at, mode) == replay.market.link_runtime(reference)
    try:
        replay.market.link_runtime(invalid)
    except ValueError as exc:
        assert "incompatible receive guards" in str(exc), exc
    else:
        raise AssertionError("imposed a minimum absent from the transfer alternative")
    assert ["after", 2] in plan["direct"][6]["guards"]
    assert ["positive", 1] in plan["direct"][6]["guards"]
    proof = certificate(variant, plan, code, at)
    # The split is local to the proof. The exact body, including both
    # JUMPIs and the final JUMP, is still checked in one native fact.
    path = proof.split("theorem trade3_checked", 1)[1].split("have facts := trade3_block1", 1)[0]
    assert path.count("ReadPath.splitBlock") == 2 and path.count("ReadPath.block") == 3
    assert path.count("validReject") == 2 and path.count("rw [destinations]") == 1
    accepted(proof)

    # Rebuild traces *from* the changed bytes. A stale trace mismatch would
    # only test the opcode reader. Preserve every instruction boundary.
    bad = bytearray(code)
    for pc, old, new in [(at["ethInput"] + 5, 0x11, 0x10),
                         (at["receive"] + 4, 1, 2),
                         (at["tokenOutput"] + 2, 36, 4)]:
        assert bad[pc] == old, (pc, bad[pc])
        bad[pc] = new
    # Same opcode shape and another valid JUMPDEST after the last split.
    pc = at["ethToTokenTransferOutput.body"] + 19
    assert bad[pc:pc+4] == b"\x61" + at["ethOutput"].to_bytes(2, "big") + b"\x56"
    bad[pc+1:pc+3] = at["ethInput"].to_bytes(2, "big")
    # Reuse of the gate's validReject cannot justify a guard that jumps to
    # another instruction boundary, even if it too is a valid JUMPDEST.
    pc = at["acquireTI"] - 3
    assert bad[pc:pc+3] == bytes([0x60, at["reject"], 0x57])
    bad[pc+1] = next(dest for dest in replay.jumpdests(code) if dest < at["reject"])
    text = certificate(source, plan, bytes(bad), at)
    try:
        replay.check(text)
    except subprocess.CalledProcessError as exc:
        out = exc.stdout + exc.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", out)
        assert errors and not any("timeout" in msg for _, msg in errors), out
        lines = text.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        expect = {"direct", "trade0_checked", "trade1_checked", "trade6_checked",
                  "trade3_checked", "trade4_checked", "trade5_checked", "trade7_checked", "receiveGuard_checked"}
        assert failed == expect, (expect, failed, out)
        assert any(lines[int(n)-1].strip() == "parsed := by native_decide" and
                   "native_decide" in msg for n, msg in errors), out
    else:
        raise AssertionError("accepted stale guards, changed calldata offsets or receiver amount")
    print("All direct guards and receive passed on changed DSL, nine independent obligations rejected")


if __name__ == "__main__":
    main()
