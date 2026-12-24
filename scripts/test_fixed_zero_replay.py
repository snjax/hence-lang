"""Replay Token's zero-transfer branches against its unchanged DSL.

    python3 -B scripts/hence_alpha.py build examples/fixed/Token.lean .work/Zero \
        --engine fixed --trust native --zero-transfer-percent 20 --expected-calls 100
    python3 -B scripts/test_fixed_zero_replay.py .work/Zero
"""
import argparse
from dataclasses import replace
from pathlib import Path
import re
from unittest.mock import patch

import fixed_views as views


SOURCE = views.fixed.ROOT / "examples/fixed/Token.lean"


def wrong_predicate(code, offset):
    # PUSH1 amountOffset, CALLDATALOAD, DUP1, ISZERO. The shared exit has
    # [dst, src, offset, length, amount] on the stack. DUP5 tests dst instead.
    prefix = bytes([0x60, offset, 0x35, 0x80, 0x15])
    assert code.count(prefix) == 1
    pc = code.index(prefix) + 3
    return code[:pc] + b"\x84" + code[pc+1:]


def check_credit_bounds():
    # Exercise both replay strategies independently of the method or its ABI.
    views.fixed._lake("env", "lean", "--trust=0", "--stdin", source="""
import Hence.IR.Auto.Batch.AddressLocal
open Hence IR.Auto.Batch.AddressTail

example (x : Nat) (h : x < 2^256) : DSL.Checked.add x 0 = some x := by
  normalize_credit (grind only)
example (x : Nat) (h : x < 2^256) : DSL.Checked.add x 0 = some x := by
  normalize_credit (fail)
example : DSL.Checked.add (2^256) 0 = none := by
  try normalize_credit (grind only)
  decide +kernel
""")


def check(package):
    program = SOURCE.read_text()
    proposal = views.propose(views.prelude(SOURCE), SOURCE.stem)
    compile_runtime = views.fixed_update_image.compile_runtime
    original = views._image(package, "runtime")
    suffix = views._suffix_hint(views._image(package, "creation"))

    def regenerate(code):
        # Inject the compiler mistake before lifting. All traces, constructor
        # bytes and Lean statements must be generated from this exact runtime.
        def compile_image(*args, **kwargs):
            image = compile_runtime(*args, **kwargs)
            assert image.code == original
            return replace(image, code=code)

        with patch.object(views, "propose", return_value=proposal), \
             patch.object(views.fixed_update_image, "compile_runtime", compile_image):
            return views.generate_package("build", SOURCE, None, "native", program, mixed_built=True,
                                          expected_calls=100, zero_transfer_percent=20,
                                          allow_constructor_suffix=suffix)

    good = regenerate(original)
    check_credit_bounds()
    for name, contents in good.items():
        assert contents == (package / name).read_text(), name
    assert views.replay(good, "native")["theorem"] == "Hence.Request.delivered"
    print("Token zero-transfer branches verified", flush=True)

    for method, offset, tactic in (("transfer", 36, "replay_address_updates"),
                                   ("transferFrom", 68, "replay_pair_updates")):
        wrong = regenerate(wrong_predicate(original, offset))
        assert wrong["abi.json"] == good["abi.json"]
        try:
            views.replay(wrong, "native")
        except SystemExit as exc:
            lines = wrong["Certificate.lean"].splitlines()
            # A replay timeout or a failed byte/trace check is not a semantic rejection.
            message = str(exc)
            if (f'replay failed for method "{method}"' not in message or
                    "unresolved obligations" not in message or "timeout" in message):
                raise
            errors = re.findall(r"(\w+\.lean):(\d+):\d+: error:", message)
            if not errors or any(file != "Certificate.lean" or
                                 not lines[int(n)-1].strip().startswith(tactic) for file, n in errors):
                raise
            print(f"Wrong {method} zero predicate rejected by {tactic}", flush=True)
        else:
            raise AssertionError(f"accepted incorrect {method} zero predicate")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    check(parser.parse_args().package)
