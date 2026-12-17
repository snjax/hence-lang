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
        assert failed == set(names), out
    else:
        raise AssertionError("accepted a changed storage key, return value, memory word or gas bound")


def instruction_rules():
    """Cross-check every rule against the independently generated stack and gas."""
    text = ["import FormalEVM.IR.Region.Steps", "import FormalEVM.IR.Dispatch",
            "import FormalEVM.Proof.Blocks", "namespace FormalEVM", "open EVM"]
    for op in sorted(set(segments.SHAPES) | set(range(0x60, 0x80))):
        width = op - 0x5f if 0x60 <= op <= 0x7f else 0
        size = 0 if width else segments.SHAPES[op][0]
        code = bytes([0x5b, op]) + bytes(range(1, width+1))
        # Use symbolic operands to make operand swaps visible. One arbitrary
        # value below them checks that the unused stack tail is preserved.
        entry = " ".join(f"item{chr(97+j)}" for j in range(size+1))
        proof = segments.segment("stepTest", 1, len(code), entry, ["*"], code=code, native_region=True)
        if width:
            expected = int.from_bytes(code[2:], "big")
            assert f"⟨{len(code)},[{expected},itema],m⟩" in proof, proof
        assert "unfold Storage.step" not in proof
        text.extend([f"namespace Op{op}", f"def code : Bytes := {list(code)}", proof, f"end Op{op}"])
    text.append("end FormalEVM")
    try:
        replay.check("\n".join(text))
    except subprocess.CalledProcessError as err:
        raise AssertionError(err.stdout + err.stderr) from err


def stale_regions():
    # Replay one unchanged proof on a fresh image and two substitutions.
    # Both failures must be in the byte binding, not the symbolic replay.
    body = bytes([0x7f]) + bytes(range(32)) + bytes([0x80])
    proof = segments.segment("copy", 0, len(body), "", code=body, native_region=True)
    text = ("import FormalEVM.IR.Region.Steps\nimport FormalEVM.IR.Dispatch\n"
            "import FormalEVM.Proof.Blocks\nnamespace FormalEVM\nopen EVM\n")
    failures = []
    for key, image in [("Good", body), ("Literal", body[:-2] + b"\x20\x80"), ("Opcode", body[:-1] + b"\x50")]:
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


def word_stores():
    # Extend by one word, then replace an interior word. Reuse the proof with
    # two false conclusions while keeping all opcode/byte facts identical.
    code = bytes.fromhex("604052602052")
    proof = segments.segment("stores", 0, len(code), "x y", ["a", "b"], code=code, native_region=True)
    assert "Proof.WordStore.appendWord" in proof and "Proof.WordStore.replaceWord" in proof
    text = ("import FormalEVM.IR.Region.Steps\nimport FormalEVM.IR.Dispatch\n"
            "import FormalEVM.Proof.Blocks\nnamespace FormalEVM\nopen EVM\n"
            f"def code : Bytes := {list(code)}\n" + proof)
    text += proof.replace("stores", "underpriced").replace("s 15\n", "s 14\n")
    text += proof.replace("stores", "wrongWord").replace(
        "write 32 y ++ write 32 x⟩ s :=", "write 32 b ++ write 32 x⟩ s :=")
    rejected(text + "end FormalEVM\n", ["underpriced", "wrongWord"])


def main():
    replay.lake_build.build(market_views.MODULE, replay.BOOT)
    instruction_rules()
    stale_regions()
    word_stores()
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
             ["totalSupplyBody", "balanceOfBody", "allowanceBody", "decimalsBody"])
    print("Market: all eight local getter paths verified on both layouts, four altered bodies rejected")


if __name__ == "__main__":
    main()
