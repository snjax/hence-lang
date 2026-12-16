"""Relocation of a checked caller-indexed update after CALL."""
import unittest

from allowance_fixture import ROOT
from backend import constructor, fixed_sends, fixed_update_image, fixed_updates, lift_remote


def mint(base):
    return dict(name="mint", types=["uint256"], tag=0x23b872dd, target=0,
                args=["sender", "self", "arg0"], writes=[], senderBase=base,
                effect=dict(tests=[["add", ["slot", base], ["arg", 0]],
                                   ["add", ["slot", 1], ["arg", 0]]],
                            writes=[[1, ["temp", 1]], [base, ["temp", 0]]], logs=[]))


class Sender(unittest.TestCase):
    def test_relocate(self):
        for base in (2, 256, 2**256 - 2**160):
            with self.subTest(base=base):
                out = fixed_update_image.compile_runtime(fixed_updates.Updates([]),
                    methods={"mint": (0xa0712d68, 1, False)}, sends=[mint(base)])
                key = b"\x33" + constructor.push(base) + b"\x01"
                self.assertEqual(out.code.count(key + b"\x54"), 1)
                self.assertEqual(out.code.count(key + b"\x55"), 1)
                lift_remote.trace(out.code, out.body_pc[0], effects=True, mixed=True, arithmetic=True)

    def test_invalid_layout(self):
        for row in (mint(0), mint(1), mint(True), mint(2**256 - 2**160 + 1),
                    dict(mint(2), target=2), dict(mint(2), caller=2),
                    dict(mint(2), effect=None), dict(mint(3), senderBase=2),
                    dict(mint(2), before=[["le", ["slot", 3], ["lit", 0]]])):
            with self.subTest(row=row), self.assertRaises(ValueError):
                fixed_sends.Send.parse(row)


if __name__ == "__main__":
    unittest.main()
