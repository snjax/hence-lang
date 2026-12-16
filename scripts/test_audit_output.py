"""Exercise axiom reports and grouped Lean controls from check.py."""
from contextlib import redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check
import lake_build


class Reports(unittest.TestCase):
    # A long theorem name can force Lean to wrap the axiom list.
    name = "IR.Auto.FrameProof.Remote.Sequence.Handles.rollback"
    header = f"'FormalEVM.{name}' "
    wrapped = header + "depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"

    def test_permitted(self):
        check.check_axioms(self.wrapped, [self.name])
        check.check_axioms(self.header + "does not depend on any axioms\n", [self.name])

    def test_invalid(self):
        for text in ("", self.wrapped * 2, self.wrapped.replace("Quot.sound", "sorryAx"),
                     self.wrapped.replace("propext,", "propext, extra,"), self.wrapped[:-2]):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                check.check_axioms(text, [self.name])


class LeanBatch(unittest.TestCase):
    def test_lean_inventory(self):
        import compiler_regressions as compiler

        expected = set("""
            LocalImages InferUintAction InferRows InferReadRows InferLocalRows PoolABI
            Coverage Bounds Constructor Lifetime Progress RemoteBudget SequenceBudget
            ExternalTotal LocalMethods Stitch Roles RoleEffects LPExternal Projection
            FixedPostExpr FixedPost FixedSends Preservation ServiceQuery ServiceReserve
            ServiceCharge ServiceTradeDecision InferKernelRows InferSeriesRows InferQueryRows
            LocatePair LocatePayout FixedMeasure FixedProperties AutoWorld AutoWorldProperty
        """.split())
        extra = set("""
            FixedDialogue FixedChecked FixedMax FixedMin FixedState TimedProperty Assumed
            InferRemote InferSends FixedPeer TokenPeer TokenSends RoleTokens RoleHistory
            RoleBalances RoleAssets RoleAccounts Ordered TokenCoverage TokenValues
            TokenBudget TokenMoveBudget RemoteLocal MoveLocal FramePlan
        """.split())
        for bundle in (False, True):
            names = list(check.protocol_probes(bundle))

            def collect(calls):
                for flag, source in calls:
                    self.assertEqual(flag, "--trust=0")
                    names.append(Path(source).stem.removeprefix("Test"))

            with self.subTest(bundle=bundle), patch.object(check, "lean_suite", collect), \
                    patch.object(compiler.lake_build, "build"), patch.object(compiler.lake_build, "run"):
                compiler.controls(bundle)
                check.inference_suite()
                self.assertCountEqual(names, expected | (extra if bundle else set()))

    def test_market_inventory(self):
        paths = {p.stem.removeprefix("test_market_")
                 for p in Path(__file__).parent.glob("test_market_*.py")}
        self.assertCountEqual(check.market_cases(True), paths)
        self.assertCountEqual(check.market_cases(False), paths - {"denial"})

    def test_prebuilt_imports(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / ".lake/build/lib/lean/FormalEVM/Market.olean"
            path.parent.mkdir(parents=True)
            with patch.object(lake_build, "ROOT", root), \
                    patch.object(lake_build, "lean_environment", return_value={"TEST": "fresh"}) as resolve, \
                    patch.object(lake_build, "_locked") as locked:
                with lake_build.prebuilt_imports():
                    with self.assertRaises(FileNotFoundError):
                        lake_build.build("FormalEVM.Market")
                    with self.assertRaises(ValueError):
                        lake_build.build("FormalEVM../Market")
                    path.touch()
                    lake_build.build("FormalEVM.Market")
                    locked.assert_not_called()
                    for arg in ("a.lean", "b.lean"):
                        lake_build.run(root, "env", "lean", "--trust=0", arg)
                        self.assertEqual(locked.call_args.args[0], ["lean", "--trust=0", arg])
                        self.assertEqual(locked.call_args.kwargs["env"], {"TEST": "fresh"})
                    self.assertEqual(locked.call_count, 2)
                resolve.assert_called_once_with(root)
                lake_build.build("FormalEVM.Market")
                self.assertEqual(locked.call_args.args[0], ["lake", "build", "FormalEVM.Market"])

    def test_shared_environment_without_reused_results(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            lake, lean = root / "lake", root / "lean"
            lake.write_text(f"""#!{sys.executable}
import os, sys
assert sys.argv[1] == "env"
with open("calls", "a") as f:
    print("lake", file=f)
os.environ["TEST_LEAN"] = "line one\\n" + os.environ["TEST_INPUT"]
os.execv(sys.argv[2], sys.argv[2:])
""")
            lean.write_text(f"""#!{sys.executable}
import os, sys
from pathlib import Path
assert os.environ["TEST_LEAN"] == "line one\\n" + os.environ["TEST_INPUT"]
path = Path(sys.argv[-1])
with open("calls", "a") as f:
    print(*sys.argv[1:], file=f)
print(path.read_text())
sys.exit(13 if path.read_text() == "changed" else 0)
""")
            lake.chmod(0o755)
            lean.chmod(0o755)
            for name in ("a.lean", "b.lean"):
                (root / name).write_text("original")
            output = StringIO()
            with patch.dict(os.environ, PATH=folder, TEST_INPUT="first"), \
                    patch.object(check, "ROOT", root), redirect_stdout(output):
                calls = [("--trust=0", "a.lean"), ("b.lean",)]
                check.lean_suite(calls)
                os.environ["TEST_INPUT"] = "second"
                (root / "b.lean").write_text("changed")
                with self.assertRaises(subprocess.CalledProcessError) as failure:
                    check.lean_suite(calls)
                self.assertEqual(failure.exception.returncode, 13)
            calls = (root / "calls").read_text().splitlines()
            self.assertCountEqual(calls[:3], ["lake", "--trust=0 a.lean", "b.lean"])
            self.assertCountEqual(calls[3:], calls[:3])
            self.assertIn("changed", output.getvalue())


if __name__ == "__main__":
    unittest.main()
