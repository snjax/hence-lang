"""Direct guard proofs must follow changed predicates and reject inconsistent bytes."""
import re
import subprocess

import market_replay as replay
from test_market_reserve import accepted


def guarded(source, plan, code, at):
    generated = replay.market_trades.generate(plan, code, at, replay.OPS, replay.entry_steps)
    return "\n".join([f"import {replay.market_trades.MODULE}", replay.prelude(source, plan, code, at),
                      replay.admission(plan, at), replay.decoding(plan, code, at),
                      replay.market_quotes.generate(plan, code, at),
                      replay.market_reserve.generate(plan, code, at), generated,
                      "end FormalEVM.Candidate"])


def certificate(source, plan, code, at):
    text = guarded(source, plan, code, at) + f"""
namespace FormalEVM.Request
open Candidate
theorem delivered : {replay.market_trades.claim(at, execution=True)} := direct.execution
end FormalEVM.Request
"""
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


def split_source(source):
    # The inlined ETH transfer can drop its minimum without changing swap or receive.
    source = permuted(source)
    minimum = "minTokens > 0 && deadline >="
    call = "return tokenInput(sold, minEth, deadline, recipient)"
    assert source.count(minimum) == source.count(call) == 1
    return source.replace(minimum, "deadline >=").replace(
        call, f"require deadline > block.timestamp\n    {call}")


def main():
    replay.lake_build.build(replay.market_trades.MODULE, replay.MODULE, replay.BOOT)
    source = replay.DEFAULT.read_text()
    changed = source.replace("deadline >= block.timestamp && eth > 0",
                             "maxTokens > 0 && deadline > block.timestamp && eth > 0", 1)
    changed = changed.replace("recipient != self && recipient != zero",
                              "recipient != zero && recipient != self", 1)
    variant = permuted(changed)
    split = split_source(changed)
    reference, plan, partial = replay.market.trade_plans([changed, variant, split])
    assert all(plan["direct"][i] != reference["direct"][i] for i in (1, 3, 5))
    assert plan["direct"][5]["guards"].count(["positive", 0]) == 2
    code, at, mode = replay.market.link_runtime(plan)
    assert (code, at, mode) == replay.market.link_runtime(reference)
    # The extra expiry check and the removed minimum each affect a single
    # transfer. Receive and both swap alternatives retain their old domains.
    adjusted, shifted, _ = replay.market.link_runtime(partial)
    assert adjusted != code
    assert ["positive", 0] in partial["direct"][0]["guards"]
    assert ["positive", 0] not in partial["direct"][1]["guards"]
    assert ["after", 2] not in partial["direct"][4]["guards"]
    assert ["after", 2] in partial["direct"][5]["guards"]
    accepted(certificate(split, partial, adjusted, shifted))
    assert ["after", 2] in plan["direct"][6]["guards"]
    assert ["positive", 1] in plan["direct"][6]["guards"]
    proof = certificate(variant, plan, code, at)
    # The split is local to the proof. The exact body, including both
    # JUMPIs and the final JUMP, is still checked in one native fact.
    path = proof.split("theorem trade3_checked", 1)[1].split("have facts := trade3_block1", 1)[0]
    assert path.count("ReadPath.splitBlock") == 2 and path.count("ReadPath.block") == 3
    assert path.count("validReject") == 2 and path.count("rw [destinations]") == 1
    assert path.count("TimedPath.first") == 3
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
    # Change only the price of the remaining undisturbed method. Decreasing
    # both the claim and the price table must fail on the instruction trace.
    start = at[plan["direct"][2]["name"] + ".body"]
    statement = r"(theorem trade2_checked : Guarded trade2 code reject )(\d+)"
    fee = int(re.search(statement, text)[2])
    text = re.sub(statement, lambda m: m[1] + str(fee - 1), text)
    assert f"({start}, {fee})" in text
    text = text.replace(f"({start}, {fee})", f"({start}, {fee - 1})")
    try:
        replay.check(text)
    except subprocess.CalledProcessError as exc:
        out = exc.stdout + exc.stderr
        errors = re.findall(r"Settlement\.lean:(\d+):\d+: error: ([^\n]+)", out)
        assert errors and not any("timeout" in msg for _, msg in errors), out
        lines = text.splitlines()
        failed = {next(s.split()[1] for s in reversed(lines[:int(n)]) if s.startswith("theorem "))
                  for n, _ in errors}
        expect = {"direct", "trade0_checked", "trade1_checked", "trade2_checked", "trade6_checked",
                  "trade3_checked", "trade4_checked", "trade5_checked", "trade7_checked", "receiveGuard_checked"}
        assert failed == expect, (expect, failed, out)
        assert any(lines[int(n)-1].strip() == "parsed := by native_decide" and
                   "native_decide" in msg for n, msg in errors), out
    else:
        raise AssertionError("accepted stale guards, changed calldata offsets or receiver amount")
    print("All direct guards and receive passed on changed DSL, nine changes and one false price rejected")


if __name__ == "__main__":
    main()
