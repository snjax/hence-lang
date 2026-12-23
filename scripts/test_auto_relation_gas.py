"""Check gas proposals against the indexed Auto runtime and mixed continuation PCs."""
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import auto
import auto_gas
import auto_relation
from test_indexed_relation import REGISTRY, ROOT


class IndexedGas(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        token = (ROOT / "examples/fixed/Token.hence").read_bytes()
        simple = token.replace(b"""    if limit(owner, spender) != 2^256 - 1 {
      limit(owner, spender) -= amount
    }""", b"    limit(owner, spender) -= amount")
        simple = simple.replace(b"limit(owner, spender) = amount",
                                b"limit(owner, spender) = " + str(2**256 - 1).encode())
        raw = (REGISTRY, (ROOT / "examples/auto/Limits.hence").read_bytes(), token, simple)
        cls.samples = []
        for src, data in zip(raw, auto.checker.parse_many(*raw, direct=True), strict=True):
            with TemporaryDirectory() as tmp:
                folder = Path(tmp)
                auto.prepare(folder, src, data)
                image = auto.checker.checked_image(folder, data, direct=True)
            methods = data["ast"]["contract"]["methods"]
            opts = dict(indexed=auto_relation.describe(data), mixed="constructor" in data)
            cls.samples.append((image, methods, opts))

    def test_relation_blocks(self):
        lookup = 235 + 2*25 + 2*6 + 4233 + 12
        grant = 235 + 25 + 6 + 2 + 6 + 70627 + 3 + 12
        debit = 235 + 25 + 6 + 6 + 2 + 4239 + 22128 + 3 + 12
        expected = ([lookup, grant], [lookup, lookup-25-4, grant, grant-4, debit, debit+22+1])
        for (image, methods, opts), want in zip(self.samples[:2], expected, strict=True):
            self.assertEqual(auto_gas.limits(image, methods, **opts), want)

    def test_mixed_continuations(self):
        # Token has both an indexed view and ordinary methods. The variant also
        # checks a 32-byte literal and charge without the maximum bypass.
        for i, (image, methods, opts) in enumerate(self.samples[2:]):
            self.assertEqual(opts["indexed"][-1].skip_maximum, i == 0)
            if i:
                self.assertEqual(opts["indexed"][4].value, ("lit", 2**256 - 1))
            raw = auto_gas.limits(image, methods)
            fees = auto_gas.limits(image, methods, **opts)
            self.assertEqual(fees[:4], raw[:4])
            self.assertEqual(fees[2], 4542)
            self.assertEqual(fees[4], 72000 + 1803)
            self.assertEqual(fees[5], 30000 + 50341)
            self.assertTrue(all(a > b for a, b in zip(fees[4:], raw[4:], strict=True)))

    def test_all_methods_write(self):
        image, methods, opts = self.samples[2]
        # The calculation depends on each method's entry and the explicit
        # mixed flag, even when there are no ordinary methods in the request.
        writes = replace(image, starts=image.starts[-2:])
        fees = auto_gas.limits(writes, methods[-2:], indexed=opts["indexed"][-2:], mixed=True)
        self.assertEqual(fees, [73803, 80341])

    def test_reject(self):
        image, methods, opts = self.samples[2]
        # Truncate the reservation's embedded capacity PUSH12.
        head = image.runtime.index(bytes.fromhex("600160f01b018054")) + 28
        self.assertEqual(image.runtime[head], 0x6b)
        with self.assertRaisesRegex(ValueError, f"truncated Auto PUSH at {head}"):
            auto_gas.limits(replace(image, runtime=image.runtime[:head + 12]), methods, **opts)
        with self.assertRaises(ValueError):
            auto_gas.limits(image, methods, indexed=opts["indexed"][:-1], mixed=True)
        with self.assertRaises(ValueError):
            auto_gas.limits(image, methods, mixed=True)


if __name__ == "__main__":
    unittest.main()
