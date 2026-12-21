"""Check CLI dispatch, source isolation, and the selected pool property."""
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import hence
import pool_project as pool
import pool_property as prop

EXAMPLES = pool.lp.ROOT / "examples/pools/projects"


def cli(*args, error=None):
    out, err = StringIO(), StringIO()
    with patch("sys.argv", ["hence", *map(str, args)]), redirect_stdout(out), redirect_stderr(err):
        try:
            hence.main()
        except SystemExit as exc:
            if not exc.code or not error or error not in err.getvalue():
                raise AssertionError(err.getvalue()) from exc
        else:
            if error:
                raise AssertionError("unexpected success")
    return out.getvalue()


class PoolCLI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.file = EXAMPLES / "FullStable.hence"
        cls.plan = pool.resolve(cls.file.read_bytes())

    def test_package_commands(self):
        with TemporaryDirectory() as tmp, patch.object(pool, "resolve", return_value=self.plan) as resolve:
            preview = json.loads(cli("explain", self.file))
            self.assertEqual(preview["profile"], "Stable")
            self.assertEqual(preview["pool_runtime_bytes"], 1871)
            resolve.assert_called_once_with(self.file.read_bytes())
            package = Path(tmp) / "built"
            with patch.object(pool, "prove") as prove:
                cli("build", self.file, package)
                prove.assert_called_once_with(self.plan, package, check=False)
            with patch.object(pool, "compile_images", side_effect=AssertionError("assembled during verification")):
                cli("verify", self.file, package, "--engine", "pool", error="missing input package")
            cli("build", self.file, package, "--trust", "native", error="pool does not accept --trust")

    def test_property_boundary(self):
        with TemporaryDirectory() as tmp, patch.object(pool, "compile_images", side_effect=AssertionError("assembled")):
            out = Path(tmp) / "claim.lean"
            with patch.object(prop, "prove") as prove:
                cli("prove", self.file, "--no-round-trip", "--out", out)
                prove.assert_called_once_with(self.file.read_bytes(), out)
            for flag in (("--package", tmp), ("--assume", "x<=2"), ("--trust", "native"), ("--engine", "fixed")):
                cli("prove", self.file, "--no-round-trip", *flag, error="accepts only a pool source")
            out.write_text("mine")
            with self.assertRaises(FileExistsError):
                prop.prove(self.file.read_bytes(), out)
            self.assertEqual(out.read_text(), "mine")
            modules, proof = prop.certificate(self.plan)
            self.assertTrue(all(m.startswith("Hence.DSL.") for m in modules))
            self.assertNotIn("import Hence.EVM", proof)
            self.assertIn("TokenFlow.NoRoundTrip c", proof)
            self.assertIn("PoolSource.Translation source", proof)
            self.assertIn("def source : List Nat := " + pool.lp.literal(self.plan.source), proof)
            self.assertNotIn(self.plan.source.decode(), proof)
            short = pool.resolve((EXAMPLES / "Stable.hence").read_bytes())
            with self.assertRaisesRegex(ValueError, "full Stable"):
                prop.certificate(short)


if __name__ == "__main__":
    unittest.main()
