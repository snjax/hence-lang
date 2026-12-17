"""Exercise Fixed linker fast paths without a Lean build or an EVM node."""
import unittest
from unittest.mock import patch

from . import bucket, fixed, fixed_dispatch, fixed_update_image, fixed_updates, generate


class LinkSearch(unittest.TestCase):
    def test_relocation_matches_generic_linker(self):
        # Aliased targets, both jump directions, PUSH0, and self-references
        # whose own operand widens when moving the start of the body.
        source = generate.Image()
        source.emit("a: alias: DEST @reject JUMPI @b @b @a 0xffff b: DEST @b @alias JUMP")
        prepared = source.prepared()
        fast = prepared.relocatable()
        for edge in (256, 65536):
            for pc in range(edge - 16, edge + 3):
                for reject in (0, 5, pc - 1):
                    with self.subTest(pc=pc, reject=reject):
                        expected = source.fixed(pc, reject)
                        self.assertEqual(fast.fixed(pc, reject), expected)
                        code, _ = expected
                        self.assertTrue(source.could_match(code, pc))
                        self.assertTrue(prepared.could_match(code, pc))
                        self.assertFalse(source.could_match(code[:-1], pc))
                        self.assertFalse(source.could_match(code + b"\x00", pc))
        for text in ("a: DEST ALIGN2 b: STOP", "TABLE"):
            body = generate.Image(text.split()).prepared()
            self.assertIs(body.relocatable(), body)
        for text, reason in (("a: a:", "duplicate"), ("reject:", "duplicate"), ("@absent", "undefined")):
            with self.assertRaisesRegex(ValueError, reason):
                generate.Image(text.split()).prepared().relocatable()

    def test_pricing_matches_full_constructor(self):
        plan = dict(types=["address", "uint"], bindings=[(0, "arg", 0)],
                    credit=(1, "arg", 1), nonzero=[0], width=1, allow_suffix=True)
        for ctor in (None, plan):
            prices = fixed_dispatch.Pricing({}, ctor, None)
            for length in (31, 32, 33, 255, 256, 257, 24576):
                for byte in (0, 1, 255):
                    code = bytes([byte]) * length
                    self.assertEqual(prices.deploy(code), fixed_dispatch.deployment(code, ctor))

    def test_reuse_and_replay(self):
        tags = (0, 0x11000000, 0x18000000, 0x22000100, 0x37012345, 0x40000001)
        rows = fixed.Getters.parse([[f"g{i}", i, "uint256", 1 if i == 1 else None] for i in range(len(tags))])
        methods = {f"g{i}": (tag, int(i == 1), True) for i, tag in enumerate(tags)}

        def build(**opts):
            return fixed_update_image.compile_runtime(fixed_updates.Updates([]), getters=rows,
                                                      methods=methods, **opts)

        for sized in (False, True):
            opts = dict(expected_calls=1000, minimax_dispatch=True, price_headers=True,
                        call_weights={"g2": 2, "g4": 6, "0xffffffff": 3}, sized_entry=sized)
            with patch.object(fixed_dispatch, "rank_headers", wraps=fixed_dispatch.rank_headers) as rank:
                image = build(**opts)
                cached = rank.call_count
                rank.reset_mock()
                with patch.object(fixed_dispatch, "cache", lambda f: f), \
                     patch.object(generate.Image, "relocatable", lambda s: s):
                    self.assertEqual(build(**opts), image)
                self.assertGreater(rank.call_count, cached)
            self.assertEqual(image.encoding, "sizedAbsolute" if sized else "absolute")
            self.assertEqual(build(match_code=image.code), image)
            # A changed PUSH immediate passes the quick filter. Independent
            # relocation and full image equality must still reject it.
            changed = bytearray(image.code)
            changed[image.body_pc[0] - 2] ^= 1
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                build(match_code=bytes(changed))
            with patch.object(bucket, "fixed_layout", side_effect=AssertionError("unnecessary relocation")):
                damaged = image.code[:-1] + bytes([image.code[-1] ^ 1])
                with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                    build(match_code=damaged)


if __name__ == "__main__":
    unittest.main()
