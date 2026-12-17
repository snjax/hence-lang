"""Check opt-in Fixed layout selection and replay without optimizer hints."""
from contextlib import redirect_stderr
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import fem
import fixed_project as project
import fixed_views as views
from backend import fixed_update_image, fixed_updates
from test_fixed_pairs import plans

ROOT = views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"
TOKEN = EXAMPLES / "Token.lean"


class Latest(unittest.TestCase):
    def test_manifest_and_profiles(self):
        for guided in (True, False):
            sized = project.automatic_profiles(guided, sized=True)
            for profile in sized.values():
                self.assertNotIn("invert_max", profile)
                profile["invert_max"] = True
            self.assertEqual(project.automatic_profiles(guided, latest=True), sized)
        for example in ("Pool.json", "Market.json"):
            spec = {k: str(EXAMPLES / v) for k, v in json.loads((EXAMPLES / example).read_text()).items()}
            with TemporaryDirectory() as tmp:
                src = Path(tmp) / "project.json"
                src.write_text(json.dumps(dict(spec, optimization="auto-latest")))
                plan = project.read(src)
                self.assertEqual(plan.profiles, sized)
                for i in range(len(plan.paths)):
                    self.assertEqual(project.generation_options(plan, i, {}), sized["providers" if i else "client"])

    def test_guard_policy(self):
        for guided in (True, False):
            profiles = project.automatic_profiles(guided, latest=True)
            for paired, remote in ((True, True), (False, False), (False, True)):
                opts = views.automatic_layout(paired=paired, remote=remote, require_guard=False, guided=guided)
                self.assertEqual(opts, profiles["client"])
            provider = profiles["providers"]
            direct = views.automatic_layout(paired=True, remote=False, require_guard=False, guided=guided)
            self.assertEqual(direct, provider)
            guarded = views.automatic_layout(paired=True, remote=False, require_guard=True, guided=guided)
            del provider["packed_entry"], provider["stack_windows"]
            self.assertEqual(guarded, dict(provider, guarded=True))
            self.assertNotIn("skip_unlimited", direct)

    def test_recovery(self):
        for unlimited, indexed in ((True, True), (True, False), (False, True)):
            updates = fixed_updates.Updates(plans(unlimited=unlimited, events=indexed))
            self.assertEqual(views.indexed_finite(updates), unlimited and indexed)
            for locked in (True, False):
                opts = views.automatic_layout(paired=True, remote=False, require_guard=locked, guided=False)
                opts["invert_max"] &= views.indexed_finite(updates)
                for skip in (True, False):
                    image = fixed_update_image.compile_runtime(updates, **opts, skip_unlimited=skip)
                    self.assertEqual(image.guarded, locked)
                    self.assertEqual(bytes.fromhex("80548019") in image.code, indexed and unlimited)
                    self.assertEqual(image, fixed_update_image.compile_runtime(updates, guarded=locked, match_code=image.code))

    def test_flags(self):
        base = ["fem.py", "build", str(TOKEN), "output", "--optimize", "--engine"]
        for args, diagnostic in ((["project"], "requires --engine fixed"),
                                 (["fixed", "--direct-entry"], "cannot be combined"),
                                 (["fixed", "--compact-pairs"], "cannot be combined")):
            with patch.object(sys, "argv", base + args), redirect_stderr(StringIO()) as errors:
                with self.assertRaises(SystemExit):
                    fem.main()
                self.assertIn(diagnostic, errors.getvalue())
        with patch.object(sys, "argv", base + ["fixed", "--skip-unlimited", "--expected-calls", "100"]):
            with patch.object(views, "run") as run:
                fem.main()
            self.assertTrue(run.call_args.kwargs["optimize"])
            self.assertTrue(run.call_args.kwargs["skip_unlimited"])
            self.assertEqual(run.call_args.kwargs["expected_calls"], 100)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_package(self):
        with TemporaryDirectory() as tmp:
            built, scoped = Path(tmp) / "built", Path(tmp) / "scoped"
            def run(action, folder, *args):
                subprocess.run([sys.executable, "-B", "scripts/fem.py", action, TOKEN, folder,
                                "--engine", "fixed", "--trust", "native", *args], cwd=ROOT, check=True)
            scope = EXAMPLES / "Token.scope.json"
            run("build", built, "--optimize")
            run("verify", built)
            run("certify", scoped, "--optimize", "--pair-scope", scope)
            self.assertIn("80548019", (built / "runtime.hex").read_text())
            self.assertEqual({f.name: f.read_bytes() for f in built.iterdir()},
                             {f.name: f.read_bytes() for f in (scoped / "package").iterdir()})


if __name__ == "__main__":
    unittest.main()
