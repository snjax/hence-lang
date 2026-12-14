"""Negative controls for the history ABI comparison, without editing archived artifacts."""
import unittest
from unittest.mock import patch

import history_abi as abi


def item(name):
    return next(row for row in abi.read(abi.ERC20 / "abi.json") if row.get("name") == name)


class Controls(unittest.TestCase):
    def test_function(self):
        row = item("balanceOf")
        base = abi.entry(row)
        self.assertEqual(base.wire, "0x70a08231")
        self.assertEqual(base, abi.entry(row | {"inputs": [{"type": "address", "name": "lp"}]}))
        for edit, diff in [({"outputs": [{"type": "bool"}]}, "outputs"),
                           ({"stateMutability": "pure"}, "mutability"),
                           ({"inputs": [{"type": "uint256"}]}, "inputs,wire")]:
            self.assertEqual(base.diff(abi.entry(row | edit)), diff)

    def test_event(self):
        row = item("Transfer")
        base = abi.entry(row)
        self.assertEqual(base.indexed, "110")
        self.assertEqual(base.diff(abi.entry(row | {"anonymous": True})), "anonymous,wire")
        row["inputs"][0]["indexed"] = False
        self.assertEqual(base.diff(abi.entry(row)), "indexed")

    def test_typed_error(self):
        row = item("ERC20InsufficientBalance")
        base = abi.entry(row)
        self.assertEqual(base.kind, "error")
        self.assertEqual(base.wire, "0xe450d38c")
        self.assertEqual(base.diff(abi.entry(row | {"inputs": row["inputs"][1:]})), "inputs,wire")

    def test_fallback(self):
        old = next(r for r in abi.read(abi.UNI / "upstream/uniswap_exchange.json")
                   if r.get("name") == "__default__")
        base = abi.entry(old, legacy=True)
        self.assertEqual(base.wire, "-")
        self.assertEqual(base, abi.entry({"type": "fallback", "stateMutability": "payable"}))
        self.assertNotEqual(base, abi.entry({"type": "receive", "stateMutability": "payable"}))
        self.assertNotEqual(base, abi.entry(old | {"stateMutability": "payable"}))
        with self.assertRaises(AssertionError):
            abi.entry(old | {"stateMutability": "nonpayable"}, legacy=True)

    def test_ambiguity(self):
        with self.assertRaisesRegex(AssertionError, "duplicate"):
            abi.index([item("name"), item("name")])
        with patch.object(abi, "digest", return_value="0x12345678" + "0" * 56):
            with self.assertRaisesRegex(AssertionError, "ambiguous"):
                abi.index([item("name"), item("symbol")])

    def test_terms(self):
        supply = abi.entry(item("totalSupply"))
        shares = abi.index([item("totalSupply") | {"name": "totalShares"}])
        self.assertNotIn(supply, shares.values())
        aliases = abi.candidates("uniswap", "V1", supply, shares, ["totalShares"])
        self.assertEqual(supply.diff(aliases["totalShares()"]), "name,wire")
        with self.assertRaisesRegex(AssertionError, "unresolved alias"):
            abi.candidates("uniswap", "V1", supply, shares, ["shares"])


if __name__ == "__main__":
    unittest.main()
