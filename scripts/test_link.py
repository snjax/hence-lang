"""Fast regressions for the pool linker. Full kernel checks run via verify_link.py."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from link import compile_images
from link_proof import IMAGES, ROOT, Link, Origin, gas, proof, read_image
from verify_link import verify


def declaration(pool=256, a=30, b=40):
    return ("link Liquidity nonzero outsideCancunPrecompiles "
            f"{{ pool := {pool}, assetA := {a}, assetB := {b} }}\n")


class LinkTests(unittest.TestCase):
    def test_closed(self):
        self.assertEqual(Link.parse(declaration()), Link(256, 30, 40))
        self.assertEqual(Link.parse(declaration(11, 2**160-1, "0x00fF")), Link(11, 2**160-1, 255))
        for args in [(256, 256, 40), (256, 30, 256), (256, 40, 40), (-1,), (2**160,),
                     (256, 2**160), (256, 30, 2**160), ("0x" + "0"*40 + "b",),
                     (0,), (256, 1), (256, 30, 10)]:
            with self.assertRaises(ValueError):
                Link.parse(declaration(*args))
        for malformed in (declaration() + "#eval 0", declaration().replace("assetB", "assetA"),
                          declaration().replace("nonzero", ""), declaration().replace("pool", "x"),
                          declaration().replace(", assetB := 40", "")):
            with self.assertRaises(ValueError):
                Link.parse(malformed)

    def test_origin(self):
        with patch("link_proof.run", side_effect=AssertionError("should reject before execution")):
            for sender, nonce in [(10, 0), (2**160, 0), (11, -1), (11, 2**64-3)]:
                with self.assertRaises(ValueError):
                    Origin(sender, nonce).link()

    def test_original(self):
        images = compile_images(Link.parse(declaration()))
        self.assertEqual(images, {k: read_image(ROOT / "backend" / (k + ".hex")) for k in IMAGES})
        self.assertEqual(gas(*[images[k] for k in IMAGES[:2]]), (298, 75618, 356316))

    def test_relocation(self):
        compile_images(Link.parse(declaration()))
        import liquidity
        _, baseline = liquidity.runtime()
        for a, b in [(0xfe << (8*x), 0x71 << (8*y)) for x in range(20) for y in range(20)] + [
            (2**159+1, 2**159), (2**160-1, 2**160-256), (11, 12)
        ]:
            link = Link(13, a, b)
            code, actual = liquidity.runtime(link.pool, a, b)
            self.assertEqual(len(code), link.pc(1402))
            self.assertEqual({k: link.pc(v) for k, v in baseline["labels"].items()}, actual["labels"])

    def test_no_assembler(self):
        subprocess.run([sys.executable, "-B", "-c",
                        "import verify_link,sys\n"
                        "assert not {'generate', 'link', 'liquidity', 'v1'} & sys.modules.keys()"],
                       cwd=ROOT / "scripts", check=True)

    def test_tamper(self):
        source = (ROOT / "examples/pools/Linked.fem").read_text()
        images = compile_images(Link.parse(source))
        with TemporaryDirectory() as tmp, patch("verify_link.audit", side_effect=AssertionError(
                "mismatching bytes and sources should fail before Lean is invoked")):
            folder = Path(tmp)
            proof(folder, source, images)
            for rel in ["PoolLink.lean", "link.fem", "PoolLink/Liquidity/Certified.lean",
                        "lakefile.toml"] + [k + ".hex" for k in IMAGES]:
                path = folder / rel
                content = path.read_bytes()
                if rel.endswith(".hex"):
                    path.write_bytes(b"0x" + bytes([int(content[2:4], 16) ^ 1]).hex().encode() + content[4:])
                else:
                    path.write_bytes(content + b" ")
                with self.assertRaises(ValueError, msg=rel):
                    verify(source, folder)
                path.write_bytes(content)
            with self.assertRaises(ValueError):
                verify(declaration(), folder)
            (folder / "unexpected").write_text("surplus file")
            with self.assertRaises(ValueError):
                verify(source, folder)


if __name__ == "__main__":
    unittest.main()
