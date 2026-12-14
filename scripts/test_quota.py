"""Run both real packaging paths plus rejection and tamper checks without network access."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import quota


class BundleTests(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.out = self.root / "bundle"

    def cli(self, action, policy="reporting", ok=True, **kwargs):
        args = dict(creator=11, proxy=512, first=2**160-1, second=1026)
        args.update(kwargs)
        argv = [sys.executable, quota.ROOT / "scripts/quota.py", action,
                "--out", self.out, "--policy", policy]
        for name, value in args.items():
            argv.extend([f"--{name}", str(value)])
        result = subprocess.run(argv, cwd=self.root, text=True, capture_output=True)
        self.assertEqual(result.returncode == 0, ok, result.stdout + result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        return result.stdout if ok else result.stderr

    def test_reporting(self):
        # Decreasing implementation addresses exercise 160-bit wraparound in the linker.
        built = self.cli("build")
        verified = self.cli("verify", first=hex(2**160-1), proxy="0x200")
        self.assertEqual(built.removeprefix("build"), verified.removeprefix("verify"))
        self.assertIn("overwrite", self.cli("build", ok=False))
        self.assertIn("missing", self.cli("verify", "spending", ok=False))
        self.assertIn("mismatch", self.cli("verify", creator=12, ok=False))
        self.assertIn("mismatch", self.cli("verify", first=1026, second=2**160-1, ok=False))
        layout = json.loads((self.out / "storage.json").read_bytes())
        self.assertEqual(layout["v3AdminMarker"], str(2**160))
        self.assertEqual(layout["v3SpentScale"], 1000)
        for n, expected in enumerate([["setLimit", "upgrade", "available"],
                                      ["consume", "available", "rebase"],
                                      ["consume", "available", "spentMilli"]], 1):
            abi = json.loads((self.out / f"v{n}.abi.json").read_bytes())
            self.assertEqual([x["name"] for x in abi], expected)
        # A package is data. The verifier never runs the supplied Lean source.
        (self.out / "Certificate.lean").write_text("invalid source")
        self.assertIn("Artifact mismatch in Certificate.lean", self.cli("verify", ok=False))

    def test_spending(self):
        self.cli("build", "spending", first="0x401")
        self.cli("verify", "spending", first=1025)
        files = {p.name: p.read_bytes() for p in self.out.iterdir()}
        self.assertNotIn("v3.abi.json", files)
        self.assertEqual(files["proxy.init.hex"], (quota.upgrade.HERE / "proxy.init.hex").read_bytes())
        self.assertEqual(len(json.loads(files["abi.json"])), 4)
        self.assertIsNone(json.loads(files["storage.json"])["v3AdminMarker"])
        # Independently exercise the kernel checks, bypassing the file comparator.
        source = files["Certificate.lean"].decode()
        for have, altered in [("[52, 96,", "[53, 96,"), ('"setLimit"', '"renamed"'),
                              ("[[920339381,", "[[0,"), ("⟨0, 1, 2, 3, 2,", "⟨9, 1, 2, 3, 2,")]:
            self.assertIn(have, source)
            source = source.replace(have, altered, 1)
        with self.assertRaises(ValueError) as mutation:
            quota.check_proof(source)
        self.assertEqual(str(mutation.exception).count("is false"), 4, str(mutation.exception))
        for name, data in files.items():
            with self.subTest(name=name):
                path = self.out / name
                path.write_bytes(bytes([data[0] ^ 1]) + data[1:])
                with self.assertRaisesRegex(ValueError, "mismatch"):
                    quota.verify(self.out, files)
                path.unlink()
                with self.assertRaisesRegex(ValueError, "missing"):
                    quota.verify(self.out, files)
                path.write_bytes(data)
        extra = self.out / "unexpected"
        extra.write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "Unexpected"):
            quota.verify(self.out, files)
        extra.unlink()
        original = self.out / "abi.json"
        target = self.root / "other"
        original.rename(target)
        original.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "mismatch"):
            quota.verify(self.out, files)

    def test_invalid(self):
        for args in [dict(policy="other"), dict(second=512), dict(first=0), dict(proxy=10),
                     dict(first=2**160), dict(creator=-1), dict(creator="0xZZ"), dict(proxy="11;")]:
            with self.subTest(args=args):
                self.cli("build", ok=False, **args)
                self.assertFalse(self.out.exists())
        self.out.symlink_to(self.root / "missing")
        self.assertIn("overwrite", self.cli("build", ok=False))

    def test_axiom_filter(self):
        report = "\n".join(f"'QuotaPackage.{n}' depends on axioms: [propext]" for n in quota.PROOFS)
        quota.audit(report)
        for bad in ["", report.replace("propext", "untrusted"), report+"\n"+report]:
            with self.assertRaisesRegex(ValueError, "axioms"):
                quota.audit(bad)


if __name__ == "__main__":
    unittest.main()
