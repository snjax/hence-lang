"""Check opt-in Fixed layout selection and replay without optimizer hints.

Set FIXED_LEAN=1 for package replay. Add FIXED_ANVIL=1 to exercise the
guarded Token on Cancun with gas limits derived from its checked package.
"""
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

import hence_alpha as hence
import fixed_project as project
import fixed_views as views
from backend import fixed_update_image, fixed_updates
from test_fixed_pairs import plans

ROOT = views.fixed.ROOT
EXAMPLES = ROOT / "examples/fixed"
TOKEN = EXAMPLES / "Token.lean"


def token_cli(action, folder, *args):
    return subprocess.check_output([sys.executable, "-B", "scripts/hence_alpha.py", action, TOKEN, folder,
                                    "--engine", "fixed", "--trust", "native", *args], cwd=ROOT, text=True)


class Latest(unittest.TestCase):
    def test_history_selector_compatibility(self):
        scope = EXAMPLES / "Token.scope.json"
        requests = views.call_rows(scope)
        self.assertEqual(views.selector_counts(requests), views.call_counts(scope))
        self.assertEqual(sum(views.call_counts(scope).values()), len(requests))

    def test_manifest_and_profiles(self):
        for guided in (True, False):
            sized = project.automatic_profiles(guided, sized=True)
            for profile in sized.values():
                self.assertNotIn("invert_max", profile)
                profile.update(invert_max=True, early_allowance=True)
            self.assertEqual(project.automatic_profiles(guided, latest=True), sized)
        for example in ("Pool.json", "Market.json"):
            spec = {k: str(EXAMPLES / v) for k, v in json.loads((EXAMPLES / example).read_text()).items()}
            with TemporaryDirectory() as tmp:
                src = Path(tmp) / "project.json"
                src.write_text(json.dumps(dict(spec, optimization="auto-latest")))
                plan = project.read(src)
                expected = project.automatic_profiles(False, latest=True, paired_client=example == "Pool.json")
                self.assertEqual(plan.profiles, expected)
                for i in range(len(plan.paths)):
                    self.assertEqual(project.generation_options(plan, i, {}), expected["providers" if i else "client"])

    def test_guard_policy(self):
        for guided in (True, False):
            profiles = project.automatic_profiles(guided, latest=True)
            for paired, remote in ((True, True), (False, False), (False, True)):
                opts = views.automatic_layout(paired=paired, remote=remote, require_guard=False, guided=guided)
                expected = profiles["client"].copy()
                if paired and remote:
                    expected.update(compact_debits=True, compact_indexed=True, fuse_widths=True,
                                    size_keys=True, early_topic=True)
                self.assertEqual(opts, expected)
                self.assertTrue(opts.get("guarded", True))
                self.assertFalse(opts.get("packed_entry", False))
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
                    prefix = "80548019" if skip else "8054828110"
                    self.assertEqual(bytes.fromhex(prefix) in image.code, indexed and unlimited)
                    self.assertEqual(image, fixed_update_image.compile_runtime(updates, guarded=locked, match_code=image.code))

    def test_flags(self):
        base = ["hence.py", "build", str(TOKEN), "output", "--optimize", "--engine"]
        for args, diagnostic in ((["project"], "requires --engine fixed"),
                                 (["fixed", "--direct-entry"], "cannot be combined"),
                                 (["fixed", "--compact-pairs"], "cannot be combined")):
            with patch.object(sys, "argv", base + args), redirect_stderr(StringIO()) as errors:
                with self.assertRaises(SystemExit):
                    hence.main()
                self.assertIn(diagnostic, errors.getvalue())
        with patch.object(sys, "argv", base + ["fixed", "--skip-unlimited", "--expected-calls", "100"]):
            with patch.object(views, "run") as run:
                hence.main()
            self.assertTrue(run.call_args.kwargs["optimize"])
            self.assertTrue(run.call_args.kwargs["skip_unlimited"])
            self.assertEqual(run.call_args.kwargs["expected_calls"], 100)

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == "1", "set FIXED_LEAN=1 for Lean")
    def test_package(self):
        with TemporaryDirectory() as tmp:
            built, scoped = Path(tmp) / "built", Path(tmp) / "scoped"
            scope = EXAMPLES / "Token.scope.json"
            token_cli("build", built, "--optimize")
            token_cli("verify", built)
            token_cli("certify", scoped, "--optimize", "--pair-scope", scope)
            self.assertIn("8054828110", (built / "runtime.hex").read_text())
            self.assertEqual({f.name: f.read_bytes() for f in built.iterdir()},
                             {f.name: f.read_bytes() for f in (scoped / "package").iterdir()})

    @unittest.skipUnless(os.environ.get("FIXED_LEAN") == os.environ.get("FIXED_ANVIL") == "1",
                         "set FIXED_LEAN=1 and FIXED_ANVIL=1 for checked Cancun budgets")
    def test_guarded_gas(self):
        from test_fixed_funding import bound_transaction
        from test_fixed_token import chain, exercise

        self.assertTrue(__debug__, "the Token fixture needs assertions enabled")
        with TemporaryDirectory() as tmp:
            package = Path(tmp) / "guarded"
            build = token_cli("build", package, "--gas", "--optimize", "--skip-unlimited",
                              "--call-history", EXAMPLES / "Token.scope.json")
            report = json.loads(build.splitlines()[-1])
            self.assertEqual(report, json.loads(token_cli("verify", package, "--gas").splitlines()[-1]))
            methods = {m["selector"]: m for m in report["gas"]["methods"]}
            self.assertEqual(len(methods), 6)
            self.assertTrue(all(m["status"] == "conditional" for m in methods.values()))
            self.assertIn("80548019", (package / "runtime.hex").read_text())
            with chain.anvil() as rpc:
                send = rpc.send
                priced, short = [], []

                def limited(tx):
                    if not tx.get("to"):
                        return send(tx)
                    data = tx["data"]
                    size = len(bytes.fromhex(data[2:]))
                    row = methods.get(data[:10])
                    # One short probe per method per deployment, including the
                    # three-byte prefix of totalSupply(). The frame bound
                    # requires a complete selector and minimum calldata.
                    if size >= 4:
                        self.assertIsNotNone(row)
                    minimum = row["minCalldataBytes"] if row else 4
                    if size < minimum:
                        self.assertEqual(size, minimum - 1)
                        short.append(data[:10])
                        return send(tx)
                    # Retain value and malformed ABI words in rejection
                    # probes. The same cap on these is an empirical check.
                    capped = bound_transaction(tx["from"], tx["to"], data, row["frame"])
                    priced.append(row["selector"])
                    receipt = send(dict(tx, **capped))
                    if receipt["status"] == "0x0":
                        # Exhausting the budget must not pass as a DSL revert.
                        self.assertLess(int(receipt["gasUsed"], 16), int(capped["gas"], 16))
                    return receipt

                with patch.object(rpc, "send", limited):
                    exercise(rpc, package)
                self.assertEqual(set(priced), set(methods))
                self.assertEqual(len(priced), 135)
                self.assertCountEqual(short, [s[:8] if m["minCalldataBytes"] == 4 else s
                                             for s, m in methods.items()] * 3)


if __name__ == "__main__":
    unittest.main()
