"""Fast regressions for the pool linker. Full kernel checks run via verify_link.py."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from argparse import Namespace
from unittest.mock import patch

from link import compile_images
from link_proof import ROOT, Link, Origin, gas, proof, read_image, request
from verify_link import verify


def declaration(pool=256, a=30, b=40):
    return ("link Liquidity nonzero outsideCancunPrecompiles "
            f"{{ pool := {pool}, assetA := {a}, assetB := {b} }}\n")


PROFILES = (("Liquidity", 1402, (298, 75618, 356316)), ("V1", 767, (176, 65538, 219114)))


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

    def test_profile(self):
        v = Path(ROOT / "examples/pools/V1.fem")
        self.assertEqual(Link.parse(v.read_text()).profile, "V1")
        args = Namespace(source=v, profile="Liquidity", nonce=None, sender=None)
        with self.assertRaises(ValueError):
            request(args)
        args.profile = None
        self.assertEqual(request(args), (v.read_text(), None))
        args.nonce = 0
        with self.assertRaises(ValueError):
            request(args)
        args.sender = 100
        with patch("link_proof.run", return_value="30\n40\n256"):
            with self.assertRaises(ValueError):
                request(args)
            args.source = None
            args.profile = "V1"
            self.assertEqual(Link.parse(request(args)[0]), Link(256, 30, 40, "V1"))

    def test_original(self):
        for profile, _, price in PROFILES:
            link = Link(256, 30, 40, profile)
            images = compile_images(link)
            self.assertEqual(images, {k: read_image(ROOT / "backend" / (k + ".hex")) for k in link.images})
            self.assertEqual(gas(*[images[k] for k in link.images[:2]]), price)

    def test_full_addresses(self):
        for source, length, price in (("V1", 852, 237510), ("Anvil", 1512, 380119)):
            link = Link.parse((ROOT / f"examples/pools/{source}.fem").read_text())
            images = compile_images(link)
            init, runtime = [images[k] for k in link.images[:2]]
            self.assertEqual(len(runtime), length)
            self.assertEqual(gas(init, runtime)[2], price)
            self.assertEqual(link.mask, 1)
            self.assertTrue(link.shared)
            self.assertEqual(runtime.count(link.a.to_bytes(20, "big")), 1 if link.v1 else 2)
            self.assertEqual(runtime.count(link.b.to_bytes(20, "big")), 2)
        self.assertEqual(Link(256, 2**159, 2**159+1).mask, 0)
        self.assertEqual(Link(256, 2**159+128, 2**159+127).mask, 128)

    def test_relocation(self):
        compile_images(Link.parse(declaration()))
        import liquidity
        import v1
        for profile, length, _ in PROFILES:
            runtime = v1.runtime if profile == "V1" else liquidity.runtime
            _, baseline = runtime()
            for a, b in [(0xfe << (8*x), 0x71 << (8*y)) for x in range(20) for y in range(20)] + [
                (2**159+1, 2**159), (2**160-1, 2**160-256), (11, 12)
            ]:
                link = Link(13, a, b, profile)
                code, actual = runtime(link.pool, a, b)
                self.assertEqual(len(code), link.pc(length))
                labels = {k: link.pc(v) for k, v in baseline["labels"].items()}
                self.assertEqual(labels | link.extra_destinations(), actual["labels"])

    def test_no_assembler(self):
        subprocess.run([sys.executable, "-B", "-c",
                        "import verify_link,sys\n"
                        "assert not {'generate', 'link', 'liquidity', 'v1'} & sys.modules.keys()"],
                       cwd=ROOT / "scripts", check=True)

    def test_tamper(self):
        for name in ("Linked", "V1"):
            source = (ROOT / f"examples/pools/{name}.fem").read_text()
            self.reject_tamper(source, Link.parse(source))

    def reject_tamper(self, source, link):
        images = compile_images(link)
        with TemporaryDirectory() as tmp, patch("verify_link.audit", side_effect=AssertionError(
                "mismatching bytes and sources should fail before Lean is invoked")):
            folder = Path(tmp)
            proof(folder, source, images)
            binding = f"PoolLink/DSL/Examples/{link.profile}.lean"
            # The canonical algorithm must stay in the trusted checkout. The
            # package imports that family and supplies only the selected link.
            self.assertEqual((folder / binding).read_text().split(), (
                f"import FormalEVM.DSL.Contracts.{link.profile} "
                "namespace FormalEVM.DSL.Examples open scoped FormalEVM.DSL.Syntax "
                f"{source} end FormalEVM.DSL.Examples").split())
            self.assertFalse((folder / "PoolLink/DSL/Contracts").exists())
            for rel in ["PoolLink.lean", "link.fem", binding, f"PoolLink/{link.profile}/Certified.lean",
                        "lakefile.toml"] + [k + ".hex" for k in link.images]:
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
