"""Check constructor balance hints and exact initcode, independently of certificate replay."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import constructor, fixed

# A literal matching the first input marker must stay literal on the second run.
CASES = {
    "FromArg": ("n", [2, "arg", 1], "610030516002330155", ".arg 1"),
    "Constant": ("110", [2, "lit", 110], "606e6002330155", ".lit 110"),
    "FromSender": ("msg.sender", [2, "sender", 0], "336002330155", ".caller"),
    "Empty": ("0", None, "", None),
}
RUNTIME = bytes.fromhex("602a5f5260205ff3") + bytes(8)


def proposals():
    source = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.IR.Auto.Batch.AddressLayout
""" + fixed.CONSTRUCTOR.read_text() + """
open FormalEVM DSL.Fixed DSL.Fixed.Concise
"""
    for name, (amount, *_) in CASES.items():
        source += f"""
contract {name} (s, msg) {{
  state extra : Nat
  state balances : Nat[address]
  state total : Nat
  constructor(tag : uint256, n : uint256) =>
    return {{extra := tag, total := n, balances := fun a => if a = msg.sender then {amount} else 0}}
  view supply() : uint256 => s.total
}}
#eval Timed.printPlan {name}.init (address_prefix {name}.State) (some (address_field {name}.State))
"""
    source += "#eval Timed.printPlan Empty.init (address_prefix Empty.State)\n"
    rows = fixed._lake("env", "lean", "--trust=0", "--stdin", source=source).splitlines()
    assert len(rows) == len(CASES)+1 and rows[-2] == rows[-1], rows
    return map(json.loads, rows[:-1])


def check():
    for (name, (_, hint, store, term)), plan in zip(CASES.items(), proposals(), strict=True):
        assert plan.pop("width") == 2
        assert plan == {"types": ["uint", "uint"], "bindings": [[0, "arg", 0], [1, "arg", 1]],
                        "deadline": None, "nonzero": [], **({"credit": hint} if hint else {})}, (name, plan)
        decl = constructor.plan_decl(**plan)
        if hint:
            assert f"  credit := some (2, {term})\n  writes :=" in decl
        else:
            assert "credit" not in decl
        # Expected 16-byte runtime, two calldata words and fixed scalar writes.
        offset = 42 + len(bytes.fromhex(store))
        for suffix, op in ((False, "18"), (True, "10")):
            expected = bytes.fromhex(
                f"61{offset+80:04x}38{op}341715600f575b5f5ffd5b61005061{offset:04x}5f39"
                f"610010515f5561003051600155{store}6100105ff3") + RUNTIME
            assert constructor.creation(RUNTIME, **plan, allow_suffix=suffix) == expected, name

    for base in (0, 2**160):
        code = constructor.creation(RUNTIME, [], [], credit=(base, "lit", 3))
        assert code.endswith(b"\x60\x03" + constructor.push(base) + bytes.fromhex("3301556100105ff3") + RUNTIME)
    for overrides in (dict(credit=[-1, "lit", 1]), dict(credit=[2**160+1, "lit", 1]),
                      dict(credit=[0, "arg", 0]), dict(credit=[1, "sender", 1]),
                      dict(bindings=[(1, "lit", 11)]), dict(deadline=(2, 0)),
                      dict(fields=[(1, "lit", 7, None)]), dict(credits=[0])):
        proposal = dict(types=[], bindings=[], credit=[1, "lit", 7])
        proposal.update(overrides)
        try:
            constructor.creation(RUNTIME, **proposal)
        except ValueError as exc:
            assert "credit" in str(exc), exc
        else:
            raise AssertionError(f"invalid constructor accepted {overrides}")
    print("Constructor creator credits inferred and encoded, incompatible layouts rejected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    fixed._lake("build", "FormalEVM.IR.Auto.Batch.Infer", "FormalEVM.IR.Auto.Batch.AddressLayout",
                "FormalEVM.DSL.Fixed.Contract")
    check()
