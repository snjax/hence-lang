#!/usr/bin/env python3
"""The prices in the sentences of docs/little-gas.md, which test_core_docs.py cannot compare with a report.

    python3 -B scripts/test_core_gas_page.py

Each price is the difference between two forms of one contract. The bound of a method is the one that the compiler gives, and each
byte of the code costs 200 gas. Nothing is proved here. If the compiler has changed, the test says what the page has to say now."""
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core
from backend.core import codegen, upgrade

PAGE = " ".join((ROOT / "docs/little-gas.md").read_text().split())
DIAL = """contract Dial {
  state level: uint256
  event Moved(%s)
  external move(next: uint256) { emit Moved(%s) level = next }
  external view shown() = level
}
"""
GATE = """contract Gate {
  error E0() error E1() error E2() error E3()
  state left: uint256
  external fill(n: uint256) { require n < 2^128 %s left = n }
  external take(n: uint256) { require n > 0 %s require n <= 1000 %s require n <= left %s left -= n }
  external view rest() = left
}
"""
TEXT = "The amount is too large, so wait until somebody has emptied a part of this box"
BURN = "    holder.units -= amount\n    shares -= amount\n"


def compiled(text):
    """The size of the code, and the bound of each method."""
    with TemporaryDirectory(prefix="hence-gas-") as tmp:
        path = Path(tmp) / "Source.hence"
        path.write_text(text)
        program, places = upgrade.lower(json.loads(core.specification(path, "--version")), None)
    out = codegen.compile(program, codegen.Options(packing=False), places=places, library={})
    return len(out.runtime), {m["signature"]: m["gas"]["max"] for m in out.hints["methods"]}


class Prices(unittest.TestCase):
    def says(self, sentence, *numbers):
        """The page has this sentence, with these numbers for each #."""
        found = re.search(re.escape(sentence).replace(r"\#", "([0-9,]+)"), PAGE)
        self.assertIsNotNone(found, f"the page does not say any more: {sentence}")
        self.assertEqual([int(n.replace(",", "")) for n in found.groups()], list(numbers), f"in the sentence: {sentence}")

    def test_reasons(self):
        def size(*reasons):
            return compiled(GATE % reasons)[0]
        none = size("", "", "", "")
        def price(*reasons):
            return round(200 * (size(*reasons) - none) / 4, -2)
        def texts(n):
            return [f'else "{TEXT[i:i + n]}"' for i in range(4)]
        self.says("each text of 16 characters added about # gas to the constructor, each one of 32 about #, each one of 64 about #, "
                  "and each named error about #.", *(price(*texts(n)) for n in (16, 32, 64)), price(*[f"else E{i}()" for i in range(4)]))

    def test_event(self):
        new, old = (compiled(DIAL % x)[1]["move(uint256)"] for x in (("uint256", "next"), ("uint256, uint256", "level, next")))
        self.says("`emit Moved(level, next)` costs # gas more in each call than `emit Moved(next)`", old - new)

    def test_order(self):
        text = (ROOT / "examples/core/CurveLP.hence").read_text()
        self.assertEqual(text.count(BURN), 1, "burnFrom has changed")
        (size, gas), (other, more) = compiled(text), compiled(text.replace(BURN, "".join(reversed(BURN.splitlines(True)))))
        name = "burnFrom(address,uint256)"
        self.says("in the other order, its code is # bytes shorter, and the bound for a call is # gas higher.", size - other, more[name] - gas[name])


if __name__ == "__main__":
    unittest.main()
