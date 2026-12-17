"""PC-relative selector tables, measured charges and independent byte checks."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from test_fixed_dispatch import ROOT, getters
import fixed_project
import fixed_views as views
from backend import constructor, fixed_dispatch, fixed_packed
from backend.fixed_update_image import compile_runtime

TAGS = [1, 2, 3, 4, 6, 8]


def table():
    return getters(TAGS, guarded=False, packed_entry=True, expected_calls=100)


class Packed(unittest.TestCase):
    def test_forecast(self):
        out = table()
        self.assertEqual((out.encoding, out.mode), ("packed", 8))
        self.assertEqual(fixed_packed.prefix(out.code), out.mode)
        self.assertEqual(out, getters(TAGS, guarded=False, match_code=out.code))
        for i in (0, 5, 6, 11, 14 + out.mode, out.arms[0][1], len(out.code)-1):
            broken = out.code[:i] + bytes([out.code[i] ^ 1]) + out.code[i+1:]
            with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                getters(TAGS, guarded=False, match_code=broken)
        # A hot first hit favors a line, a hot empty cell favors another table.
        for weights, choice in [({"g0": 40}, "linear8"), ({"0x0000000b": 40}, "absolute")]:
            opts = dict(guarded=False, call_weights=weights, expected_calls=100000)
            best = getters(TAGS, packed_entry=True, **opts)
            self.assertEqual(best.encoding, choice)
            self.assertEqual(best, getters(TAGS, **opts))
        # A zero-suffixed tag could also be a short calldata hit.
        self.assertNotEqual(getters(TAGS + [256], guarded=False, packed_entry=True).encoding, "packed")
        with self.assertRaisesRegex(ValueError, "direct-entry"):
            getters(TAGS, packed_entry=True)
        with self.assertRaisesRegex(ValueError, "directEntry"):
            fixed_project.profiles({"providers": {"packedEntry": True}})
        hints = fixed_project.automatic_profiles(True, packed=True)
        prior = fixed_project.automatic_profiles(True, memory=True)
        self.assertTrue(hints["providers"].pop("packed_entry"))
        self.assertEqual(prior, hints)

    def test_distinct_layouts(self):
        from test_fixed_move_layout import catalogue, paths
        for base in (3, 256, 2**160):
            opts = catalogue(base)
            del opts["sends"]
            del opts["methods"]["mint"]
            image = compile_runtime(**opts, guarded=False, expected_calls=100, compact_indexed=True,
                                    compact_pairs=True, size_keys=True, fuse_widths=True, packed_entry=True)
            self.assertEqual(image, compile_runtime(**opts, guarded=False, match_code=image.code))
            self.assertEqual([p.count(".store") for p in paths(image)], [1, 3, 2])
            # Long addresses move the last landing beyond the reach of BYTE.
            self.assertEqual(image.encoding == "packed", base < 2**160)
            if image.encoding == "packed":
                self.assertEqual(image.mode, 11)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_checked_bytes(self):
        out = table()
        rows = ", ".join(f"⟨{t}, {pc}⟩" for t, pc, *_ in out.arms)
        tag, pc, *_ = out.arms[0]
        source = [
            "import FormalEVM.IR.FixedEntry", "open FormalEVM IR",
            f"def p : Bucket.Plan := {{ {out.routing}, methods := [{rows}], fallback := none }}",
            f"def c : EVM.Bytes := {list(out.code)}",
            "#guard GatedBucket.check c p true false",
            "#guard !(GatedBucket.check c p true true)",
            "#guard !(GatedBucket.check c p false false)",
            f"#guard !(FixedEntry.gate false c p ⟨{tag}, {pc}⟩ 36)",
            f"#guard !(Packed.check c {{p with methods := ⟨{tag + out.mode}, {pc+1}⟩ :: p.methods}})",
        ]
        # Header/table, occupied and empty cells, PC, revert, full selector and value.
        for i in (3, 5, 6, 11, 14+out.mode, 19+out.mode, pc-1, pc, pc+1, pc+2):
            source.append(f"#guard !(GatedBucket.check (c.set {i} {out.code[i] ^ 1}) p true false)")
        views.fixed._lake("env", "lean", "--trust=0", "--stdin", source="\n".join(source))

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_renamed_provider(self):
        program = ((ROOT / "examples/fixed/Token.lean").read_text()
                   .replace("contract Token ", "contract Units ")
                   .replace("transfer(", "send(").replace(" -= n unless max", " -= n"))
        views.build_modules(*views.MIXED, *views.address_modules(program))
        with TemporaryDirectory() as root:
            path = Path(root) / "Units.lean"
            path.write_text(program)
            files = views.generate_package("build", path, None, "native", program, mixed_built=True,
                                           guarded=False, expected_calls=100, compact_debits=True,
                                           compact_indexed=True, compact_pairs=True, size_keys=True,
                                           place_methods=True, mixed_jumps=True, fuse_widths=True,
                                           early_topic=True, packed_entry=True)
            self.assertIn(".packed ", files["Certificate.lean"])
            views.replay(files, "native")

    @unittest.skipUnless(os.environ.get("FIXED_ANVIL") == "1", "set FIXED_ANVIL=1 for receipts")
    def test_misses(self):
        sys.path.insert(0, str(ROOT / "experiment/erc20"))
        import chain
        out = table()
        with chain.anvil() as rpc:
            base = {"from": rpc.call("eth_accounts")[0], "gas": hex(2_000_000)}
            create = "0x" + constructor.creation(out.code, [], []).hex()
            base["to"] = rpc.send(dict(base, data=create))["contractAddress"]
            measured = set()
            for tag in range(0x20, 0x20 + out.mode):
                receipt = rpc.send(dict(base, data=f"0x{tag:08x}"))
                self.assertEqual(receipt["status"], "0x0")
                # Exclude intrinsic and the common JUMPDEST PUSH0 PUSH0 REVERT.
                gas = int(receipt["gasUsed"], 16) - 21028 - 5
                weights = dict.fromkeys(TAGS, 0) | {tag: 1}
                self.assertEqual(gas, fixed_dispatch.routing(TAGS, out.mode, out.encoding, weights, arms=out.arms))
                measured.add(gas)
            self.assertEqual(measured, {47, 72})
            self.assertEqual(max(measured), fixed_dispatch.worst(TAGS, out.mode, out.encoding, arms=out.arms))
            for data, value, status in (("0x", 0, "0x0"), ("0x000000", 0, "0x0"),
                                        ("0x00000001", 1, "0x0"), ("0x00000001", 0, "0x1")):
                self.assertEqual(rpc.send(dict(base, data=data, value=hex(value)))["status"], status)


if __name__ == "__main__":
    unittest.main()
