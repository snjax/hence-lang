"""Check byte stability and exercise the catalogue on changed Lean declarations."""
from dataclasses import replace
import json
from pathlib import Path
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend import fixed, three_pool


# Test-only declarations. The alternate interface intentionally changes the ABI
# without changing method bodies. It tests emission, not functional equivalence.
SAMPLES = """
open FormalEVM.DSL.Fixed
def reversed : Interface :=
  let a := FormalEVM.DSL.ThreePool.abi
  { a with methods := a.methods.reverse, events := a.events.reverse }
def changed : Interface :=
  { reversed with
    methods := reversed.methods.map (fun h =>
      if h.name == "calc_token_amount" then
        { h with inputs := [.vector .uint 5, .scalar .bool] }
      else if h.name == "fee" then { h with «view» := false }
      else h)
    events := reversed.events.map (fun e =>
      if e.name == "AddLiquidity" then { e with inputs := [(.vector .uint 5, false)] }
      else e) }
def other : Interface :=
  ⟨[], [⟨"totalSupply", [], [.scalar .uint], true⟩,
        ⟨"move", [.vector .address 2, .vector .uint 4, .scalar .bool], [], false⟩],
       [⟨"Transfer", [(.scalar .address, true), (.scalar .address, true), (.scalar .uint, false)]⟩]⟩
#eval reversed.catalogue
#eval changed.catalogue
#eval other.catalogue
#eval show IO Unit from do
  let malformed := { other with constructor := [.vector .uint 0] }
  let rejected ← try
    malformed.catalogue
    pure false
  catch _ => pure true
  unless rejected do throw (IO.userError "invalid vector width accepted")
"""


def samples():
    source = "import FormalEVM.DSL.ThreePool.Contract\n" + fixed.DRIVER.read_text() + SAMPLES
    result = fixed._lake("env", "lean", "--stdin", source=source)
    return [fixed.catalogue(json.loads(row)) for row in result.splitlines()]


def check_ambiguous():
    for methods, events in [
        ([["f", 1, 0, True], ["f", 2, 1, False]], []),
        ([["f", 1, 0, True], ["g", 1, 1, False]], []),
        ([], [["E", 1], ["E", 2]]),
    ]:
        try:
            fixed.catalogue(dict(methods=methods, events=events))
        except ValueError:
            continue
        raise AssertionError("ambiguous catalogue accepted")


def check_coverage(methods, events):
    coverage = fixed.EntryCoverage(methods)
    for name in reversed(methods):
        assert coverage.take(name) == methods[name]
    coverage.finish()
    for name, why in (("fee", "multiple emitters"), ("extra", "undeclared ABI")):
        try:
            coverage.take(name)
        except ValueError as error:
            assert why in str(error) and name in str(error)
        else:
            raise AssertionError(name)
    # A same-size change and an extension can both escape a count-only check.
    from backend import generate
    for remove, why in ((False, "missing emitters"), (True, "undeclared ABI")):
        declared = methods | {"extra": (0xFEEDF00D, 0, True)}
        if remove:
            del declared["fee"]
        try:
            three_pool.generate_body(generate.Image(), declared, events)
        except ValueError as error:
            assert why in str(error), error
            assert ("fee" if remove else "extra") in str(error), error
        else:
            raise AssertionError("incomplete body accepted")


def main():
    methods, events = three_pool.catalogue()
    reverse, (changed, topics), (other, tags) = samples()
    assert list(reverse[0].items()) == list(methods.items())
    assert list(reverse[1].items()) == list(events.items())
    assert other["totalSupply"] == (0x18160ddd, 0, True)
    assert other["move"][1:] == (7, False)
    assert tags["Transfer"] == 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
    check_ambiguous()

    name = "calc_token_amount"
    assert {k for k in methods if changed[k] != methods[k]} == {name, "fee"}
    assert methods[name][1:] == (4, True) and changed[name][1:] == (6, True)
    assert changed[name][0] != methods[name][0]
    assert changed["fee"] == (*methods["fee"][:2], False)
    assert {k for k in events if topics[k] != events[k]} == {"AddLiquidity"}
    # The committed Code module includes all runtime regions and the creation prefix.
    assert three_pool.artifacts()["Code"] == (ROOT / "FormalEVM/ThreePool/Code.lean").read_text()
    check_coverage(methods, events)
    # The event topic now comes from the inferred deposit action. Vary both
    # inputs in this emission-only test. test_three_pool_rebuild uses real DSL.
    deposit = replace(three_pool.deposit(), topic=topics["AddLiquidity"])
    three_pool._interface.cache_clear()
    try:
        with (patch.object(fixed, "load", return_value=(changed, topics)),
              patch.object(three_pool, "deposit", return_value=deposit)):
            code, pc, _ = three_pool.runtime()
    finally:
        three_pool._interface.cache_clear()
    assert changed[name][0].to_bytes(4, "big") in code
    assert topics["AddLiquidity"].to_bytes(32, "big") in code
    assert events["AddLiquidity"].to_bytes(32, "big") not in code
    assert code[pc[name]:].startswith(bytes.fromhex("5b503460c4361017"))  # length >= 4 + 6 words
    assert code[pc["fee.body"]:].startswith(bytes.fromhex("60015f5d"))  # transient lock
    print("Fixed catalogue: runtime and creation unchanged, ABI variants and ambiguity checks passed")


if __name__ == "__main__":
    main()
