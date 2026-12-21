"""Check relocations independently from the Lean replay of the generated proof."""
import unittest

import migration_relay
from account_proxy import Config
from proxy_relay import generate, OUTPUT, relocation, link
from segments import boundaries


class Relocate(unittest.TestCase):
    def test_same_bytes(self):
        self.assertEqual(OUTPUT.read_text(), generate())
        self.assertEqual(migration_relay.OUTPUT.read_text(), migration_relay.generate())

    def test_addresses_do_not_supply_opcodes(self):
        marker = int.from_bytes(bytes.fromhex("5b5760f4fd" * 4), "big")
        for wide in (False, True):
            args = marker, marker + 1, marker + 2, wide
            old, new = Config.runtime_for(*args), Config.runtime_for(*args, gated=True)
            pcs = relocation(old, new)
            self.assertEqual(pcs, {pc: pc + 5 for pc in boundaries(old)})
            self.assertEqual(link("⟨47,d.delta::n::tail,i.data⟩", pcs), "⟨52,d.delta::n::tail,i.data⟩")
            self.assertEqual(link("d.runtime[72]?.getD 0", pcs), "d.gatedRuntime[77]?.getD 0")
            self.assertEqual(link("⟨71,[71,72],mem⟩", pcs), "⟨76,[71,72],mem⟩")
            for pos in range(pcs[0], len(new)):
                damaged = bytearray(new)
                damaged[pos] ^= 1
                with self.subTest(pos=pos, wide=wide), self.assertRaises(ValueError):
                    relocation(old, bytes(damaged))

    def test_invalid_dest(self):
        with self.assertRaisesRegex(ValueError, "unresolved"):
            relocation(bytes.fromhex("600157"), bytes.fromhex("5f600257"))
        with self.assertRaisesRegex(ValueError, "truncated"):
            relocation(b"\x60", b"\x60")


if __name__ == "__main__":
    unittest.main()
