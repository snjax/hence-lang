"""Require the local native replay target to match its import closure."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import market_impact
import native_replay as native
import verify

NATIVE = SimpleNamespace(policy="native")


class NativeReplay(unittest.TestCase):
    def test_closure(self):
        imports = market_impact.dependencies(["Hence.World.Execution"])
        seen = set()
        for name in native.MODULES:
            key = "Hence." + name
            self.assertTrue(imports[key] <= seen, key)
            self.assertNotIn(key, seen)
            seen.add(key)
        self.assertEqual(seen, set(imports))

    def setUp(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(native.lake_build, "ROOT", root))
        self.build = self.enterContext(patch.object(native.lake_build, "build"))
        self.enterContext(patch.object(sys, "platform", "linux"))
        self.enterContext(patch.dict(native.os.environ, HENCE_NATIVE_REPLAY="1"))
        self.lib = root / ".lake/build/lib/lean"
        self.lib.mkdir(parents=True)
        self.paths = []
        for name in native.MODULES:
            path = self.lib / ("hence_Hence_" + name.replace(".", "_") + ".so")
            path.touch()
            self.paths.append(path)

    def test_policy(self):
        for audit in (None, *(SimpleNamespace(policy=p) for p in ("kernel", "cvc5", "z3"))):
            self.assertFalse(native.plugins("market-replay", audit))
        for profile in (None, "binary", "market", "market-factory", "three-linked"):
            self.assertFalse(native.plugins(profile, NATIVE))
        with patch.object(native.lake_build, "using_prebuilt_imports", return_value=True):
            self.assertFalse(native.plugins("three-history", NATIVE))
        with patch.dict(native.os.environ, HENCE_NATIVE_REPLAY="0"):
            self.assertFalse(native.plugins("three-history", NATIVE))
        with patch.object(sys, "platform", "darwin"):
            self.assertFalse(native.plugins("three-history", NATIVE))
        self.build.assert_not_called()

    def test_local_only(self):
        (self.lib / "hence_Hence_Request.so").touch()
        for profile in ("market-replay-model-cover", "three-history-requests", "market-factory-requests-cover",
                        "market-factory-history"):
            options = native.plugins(profile, NATIVE)
            self.assertEqual(options, tuple(f"--plugin={path}" for path in self.paths))
            self.assertEqual(self.build.call_args.args, ("+Hence.World.Execution:dynlib",))
        self.paths[0].unlink()
        self.assertFalse(native.plugins("market-replay", NATIVE))
        self.paths[0].symlink_to(self.paths[1])
        self.assertFalse(native.plugins("market-replay", NATIVE))

    def test_build_failure(self):
        self.build.side_effect = subprocess.CalledProcessError(1, ["lake"])
        self.assertFalse(native.plugins("market-replay", NATIVE))

    def test_no_retry(self):
        # The verifier must stop if elaboration with the accelerator fails.
        # Only the generated Request can use the local plugins.
        audit = Mock(policy="native")
        stages = []

        def run(cmd, **kwargs):
            self.assertEqual(cmd[:2], ["lean", "--trust=0"])
            module = Path(cmd[-1]).stem
            stages.append(module)
            flags = [x for x in cmd if str(x).startswith("--plugin=")]
            if module == "Request":
                self.assertEqual(len(flags), len(native.MODULES))
                return subprocess.CompletedProcess(cmd, 1, "", "native check failed")
            self.assertFalse(flags)
            Path(cmd[-2]).touch()
            return subprocess.CompletedProcess(cmd, 0, "ABI []\n", "")

        with (TemporaryDirectory() as tmp, patch.object(native.lake_build, "read", run),
              patch("delivery_closure.prepare", return_value=""),
              patch("delivery_closure.instrument", return_value=""),
              self.assertRaisesRegex(SystemExit, "native check failed")):
            verify.replay({"Certificate.lean": ""}, Path(tmp), "", "",
                          trust_audit=audit, inventory="market-replay")
        self.assertEqual(stages, ["Expected", "Certificate", "Request"])
        audit.collect.assert_not_called()


if __name__ == "__main__":
    unittest.main()
