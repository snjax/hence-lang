"""Local Fixed entry skips the gate, never the ABI or static-write checks."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from test_fixed_dispatch import ROOT, getters
from backend import fixed_updates
from backend.fixed_update_image import compile_runtime


class LocalEntry(unittest.TestCase):
    def test_profiles(self):
        proof = ["import FormalEVM.IR.GatedBucket", "open FormalEVM IR",
                 "set_option maxRecDepth 32000", "set_option maxHeartbeats 8000000"]
        for count, calls, encoding, miss in [
                (3, 5, "linear8", 35), (16, 100, "linear16", 181),
                (10, 275, "absolute", 44), (23, 250, "indexed", 48)]:
            with self.subTest(encoding=encoding):
                tags = [*range(1, count), 0x12340000]
                opts = dict(expected_calls=calls, call_weights={
                    f"g{i}": (4 if i < count // 2 else 3) for i in range(count)})
                old = getters(tags, **opts)
                self.assertEqual(old, getters(tags, guarded=True, **opts))
                self.assertTrue(old.guarded)
                self.assertTrue(old.code.startswith(bytes.fromhex("5f5c60")))
                image = getters(tags, guarded=False, **opts)
                self.assertFalse(image.guarded)
                self.assertEqual(image.encoding, encoding)
                self.assertNotEqual(image.dispatch_tags, tuple(reversed(tags)))
                self.assertTrue(image.code.startswith(bytes.fromhex("5f3560e01c")))
                self.assertEqual(image.code[miss:miss+4], bytes.fromhex("5b5f5ffd"))
                tag, pc, *_ = image.arms[0]
                self.assertEqual(tag, tags[-1])
                self.assertEqual(image.code[pc-8:pc], bytes.fromhex(f"5b6004361060{miss:02x}57"))
                for _, _, body, _ in image.arms:
                    self.assertEqual(image.code[body-3:body], bytes([0x60, miss, 0x57]))
                self.assertEqual(getters(tags, guarded=False, match_code=image.code), image)
                with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                    getters(tags, match_code=image.code)
                for offset in (6, pc-2, miss+3):
                    modified = bytearray(image.code)
                    modified[offset] ^= 1
                    with self.assertRaisesRegex(ValueError, "differs from local compilation"):
                        getters(tags, guarded=False, match_code=bytes(modified))

                rows = ", ".join(f"⟨{t}, {dst}⟩" for t, dst, *_ in image.route_arms)
                proof += [
                    f"def p{count} : Bucket.Plan := {{ {image.routing}, methods := [{rows}] }}",
                    f"def c{count} : EVM.Bytes := {list(image.code)}",
                    f"example : GatedBucket.check c{count} p{count} true false = true := by native_decide",
                    f"example : GatedBucket.check c{count} p{count} true = false := by native_decide",
                    f"example : GatedBucket.check (c{count}.set {pc-2} 0) p{count} true false = false := by native_decide",
                ]
        if os.getenv("FIXED_LEAN") == "1":
            with TemporaryDirectory() as tmp:
                check = Path(tmp) / "LocalEntry.lean"
                check.write_text("\n".join(proof) + "\n")
                subprocess.run(["lake", "env", "lean", "--trust=0", check], check=True, cwd=ROOT)

    def test_local_writes(self):
        updates = fixed_updates.Updates([dict(name="set", selector=1, types=["uint256"],
                                              tests=[["le", ["arg", 0], ["lit", 100]]],
                                              writes=[[0, ["arg", 0]]], logs=[])])
        out = compile_runtime(updates, guarded=False)
        self.assertEqual(out.code[out.body_pc[0]:][:3], bytes.fromhex("5f5f5d"))
        self.assertEqual(compile_runtime(updates, guarded=False, match_code=out.code), out)

    def test_external(self):
        peer = dict(name="peer", target=0, tag=1, args=[])
        for x in (dict(sends=[dict(peer, writes=[], types=[])]),
                  dict(remotes=[dict(peer, output=None)])):
            with self.assertRaisesRegex(ValueError, "requires local methods"):
                compile_runtime(fixed_updates.Updates([]), guarded=False, **x)
        for invalid in (None, 0, 1, "false"):
            with self.assertRaisesRegex(ValueError, "boolean"):
                getters([1], guarded=invalid)


if __name__ == "__main__":
    unittest.main()
