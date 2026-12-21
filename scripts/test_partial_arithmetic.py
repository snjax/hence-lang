"""Check arithmetic domains through Fixed certification and Auto bytecode execution."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_fullmath
import fixed_views
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, trial
from verify_auto import audit


AUTO = b"""contract Partial {
  state value: UInt
  constructor() { value = 3 }
  external view difference(n: UInt) = value - n
  external view quotient(n: UInt) = value / n
  external setDiff(x: UInt, y: UInt) { value = x - y }
  external setQuot(x: UInt, y: UInt) { value = x / y }
}
"""

SPLIT = b"""contract Split {
  external quote(a: UInt, b: UInt, n: UInt) {
    let q = max ? { q*a+b*q <= n }
    return q
  }
  external cover(a: UInt, b: UInt, n: UInt) {
    let q = min ? { a*q+q*b >= n }
    return q
  }
  external accept(a: UInt, b: UInt, n: UInt) {
    let q = min ? { a*q+b*q >= n }
    return 7
  }
}
"""


def extremes(_):
    # Compute the reference with arbitrary-precision integers. A divisor of
    # 2^256 is valid and must never take the zero-price branch.
    top = (1 << 256) - 1
    for n in (0, 1, top):
        yield "accept", [0, 0, n], "revert", None, {}
        yield "accept", [1, top, n], "success", 7, {}
    for a, b in [(0, 0), (0, 1), (1, 0), (2, 3), (1, top-1), (top, 0),
                 (top//2+1, top//2+1), (top, 1), (1, top), (top, top)]:
        for n in (0, 1, 5, 6, top-1, top):
            for method in ("quote", "cover"):
                if a+b == 0:
                    yield method, [a, b, n], "revert", None, {}
                else:
                    value, remainder = divmod(n, a+b)
                    if method == "cover" and remainder:
                        value += 1
                    yield method, [a, b, n], "success", value, {}


def wrong_sum(image):
    # Load a instead of b. The original guard still checks a+b.
    loads = b"\x60\x24\x35\x60\x04\x35" + auto_fullmath.SUM_DOWN
    assert image.runtime.count(loads) == 1
    image.runtime = image.runtime.replace(loads, b"\x60\x04" + loads[2:])


FIXED = """import Hence.DSL.Fixed.Contract
open Hence DSL.Fixed DSL.Fixed.Concise
contract Invalid (s, _msg) {
  state a, b : UInt
  invariant s.a - s.b = 0 ∧ s.a / 0 = 0
  constructor() => return {a := 3, b := 5}
  view first() : uint256 => s.a
  view second() : uint256 => s.b
}
"""


def cases(_):
    # All calls share a deployment. After each revert the previous value must survive.
    yield "difference", [5], "revert", None, {"value": 3}
    yield "difference", [3], "success", 0, {"value": 3}
    yield "quotient", [0], "revert", None, {"value": 3}
    yield "quotient", [2], "success", 1, {"value": 3}
    yield "quotient", [4], "success", 0, {"value": 3}
    yield "setDiff", [3, 5], "revert", None, {"value": 3}
    yield "setQuot", [3, 0], "revert", None, {"value": 3}
    yield "setDiff", [6, 4], "success", None, {"value": 2}
    yield "setQuot", [6, 0], "revert", None, {"value": 2}
    yield "setQuot", [3, 2], "success", None, {"value": 1}
    yield "setDiff", [3, 3], "success", None, {"value": 0}


def reject_invalid_state(folder):
    source, package = folder / "Invalid.lean", folder / "invalid"
    source.write_text(FIXED)
    try:
        fixed_views.run("build", source, package, "native")
    except SystemExit as error:
        if "Certificate.lean:" not in str(error) or "omega could not prove" not in str(error):
            raise
        assert not package.exists()
        print("Lean rejected the undefined initial invariant", flush=True)
        return
    raise AssertionError("certified undefined arithmetic in the initial state")


def main(anvil):
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        reject_invalid_state(root)
        folder = root / "auto"
        folder.mkdir()
        parsed = parse(AUTO)
        legacy = AUTO.replace(b"UInt", b"Nat")
        old = parse(legacy)
        assert old["ast"] == parsed["ast"] and old["abi"] == parsed["abi"]
        auto.prepare(folder, AUTO, parsed)
        other = root / "legacy"
        other.mkdir()
        auto.prepare(other, legacy, old)
        for file in ("abi.json", "creation.hex", "runtime.hex"):
            assert (folder / file).read_bytes() == (other / file).read_bytes(), file
        audit(folder, AUTO, parsed, create=True)
        split = root / "split"
        split.mkdir()
        quotes = parse(SPLIT)
        auto.prepare(split, SPLIT, quotes)
        audit(split, SPLIT, quotes, create=True)
        trial(root / "substitution", "wrong price operand", SPLIT, fault=wrong_sum, reject=True)
        if anvil:
            measure("Split", SPLIT, quotes, checked_image(split, quotes),
                    literal(split, "creation.hex", 49152), extremes)
            measure("Partial", AUTO, parsed, checked_image(folder, parsed),
                    literal(folder, "creation.hex", 49152), cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true")
    main(parser.parse_args().anvil)
