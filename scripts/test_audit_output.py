"""Exercise axiom reports and grouped Lean controls from check.py."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import patch

import check
import lake_build


class Reports(unittest.TestCase):
    # A long theorem name can force Lean to wrap the axiom list.
    name = "IR.Auto.FrameProof.Remote.Sequence.Handles.rollback"
    header = f"'Hence.{name}' "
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
            ProductRate Underflow Network LiveInputs CodeDirect CodeProbe CodeReceipts ServiceTotal ServiceJournal LocalImages InferUintAction InferRows InferReadRows InferLocalRows PoolABI
            LocalCreate LocalCreateStorage AtomicFactory AtomicFactorySource CreateBoot ReadWord WriteWord GuardSlot CopyInit CheckCreated CreateRefusal SetupPayload EmptyReply
            ClientBudget ProjectAdmission LocalSelector UpdateFilters
            Coverage Bounds Constructor Lifetime Progress RemoteBudget SequenceBudget
            ReadEstimates LeafRead MoveGas LiquidityGas FlowGas QueryGas
            ExternalTotal LocalMethods Stitch Roles AddressArguments RoleEffects LPExternal Projection
            FixedPostExpr FixedPost FixedSends Preservation ServiceQuery ServiceReserve
            ServiceCharge ServiceTradeDecision InferKernelRows InferSeriesRows InferQueryRows
            LocatePair LocatePayout FixedMeasure FixedProperties AutoWorld AutoWorldProperty
            TokenReceipts ServiceEffects ServiceTrace ServiceEvery ServiceEquiv Activation ModelReplay
            ValueReplay CompareReplay MemoryBranch EmitInv CheckedDistance SourceFits
        """.split())
        extra = set("""
            TextAudit JournalABI JournalSelfProbe Protected SwapFee LedgerClosure LedgerMiss LedgerWire
            FixedDialogue FixedChecked FixedMax FixedMin FixedState TimedProperty Assumed
            InferRemote InferSends FixedPeer TokenPeer TokenSends RoleTokens RoleHistory
            RoleBalances RoleAssets RoleAccounts Ordered TokenCoverage TokenValues
            TokenBudget TokenMoveBudget RemoteLocal MoveLocal FramePlan
            JournalBook JournalFunding LocalFrames ParticipantInputs JournalBudget MoveFrames JournalWriter JournalPartition JournalShortGas JournalDirect JournalProbe LeafBudget TreeBudget ServiceBudget ServiceNetwork ServiceRoots ServiceLeaves
            ServiceSlotPolicy ServiceVisits ServiceRootAudits ServiceProjection ServiceFunds ServiceRootInputs
            FundedInputs TokenPeers JournalTree RoleShares RoleSeed RoleInventory PairDomain PairInterleave
            PairMixedResults PairNetwork FixedReentry ServiceUnlocked ProjectNetwork ProjectSymbolic ProjectUpgrade
            ProjectContinuation ProjectProviders ProjectExecution ProjectDirect ExtractGetter
            PairGate PairRelay PairRelayStep PairProxyReturns GuardedUpgrade ProxyAdmin PairGatedSeries
            GuardedUniversal GuardedFunding LeafReplay StaticQueries StaticExhaustion StaticChildGas JournalPaymentGas
            LedgerCatalog Allowance ProxyJournal PairProxy FixedErrors ScannedTotal
        """.split())
        # The retention, linked compiler and JSON-driven proxy width tests run these directly.
        standalone = {"Retention", "StaticEffect", "PairExtension", "NoPeers", "ProxyWidths"}
        probes = {p.stem.removeprefix("Test") for p in Path(__file__).parent.glob("Test*.lean")}
        self.assertSetEqual(probes, expected | extra | standalone)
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
        self.assertCountEqual(check.market_cases(False), paths - {"access", "denial", "fee", "model", "recompile", "factory_history", "next_probe"})

    def test_auto_inventory(self):
        linked = "affine_ranges auto_local auto_quotes auto_word auto_packing auto_select auto_grouped auto_workload " \
                 "auto_quotient auto_product auto_muldiv auto_fees auto_recode"
        cases = [("auto", "--full"), ("auto_routing",), ("auto_entry",), ("auto_denials",),
                 ("auto_arguments",), ("auto_extension",), ("auto_entity",), ("auto_issuance",),
                 ("auto_bank_constructor",), ("auto_transfer",), ("auto_field_inference",),
                 ("auto_totals",), ("auto_bank_upgrade", "--linked"), ("auto_instruction",),
                 ("auto_retention",), ("auto_gas",), ("auto_leaf",), ("auto_constructor_gas",), ("atomic_tail",),
                 ("auto_curves", "--linked", "--history"),
                 *((case, "--linked") for case in linked.split())]
        for name, *_ in cases:
            path = Path(__file__).with_name(f"test_{name}.py")
            self.assertTrue(path.is_file(), str(path))
        with patch.object(check, "run") as run:
            check.auto_suite()
        self.assertCountEqual([call.args for call in run.call_args_list],
                              [(sys.executable, "-B", "scripts/test_auto_suite.py", *case)
                               for case in cases])

    def test_parallel_isolation(self):
        with TemporaryDirectory() as folder, redirect_stdout(StringIO()):
            paths = [Path(folder) / str(i) for i in range(3)]
            code = "import os,sys; open(sys.argv[1], 'x').write(str(os.getpid()))"
            check.parallel_tests((("-c", code, str(path)) for path in paths), 2)
            pids = {int(path.read_text()) for path in paths}
            self.assertNotIn(os.getpid(), pids)
            self.assertEqual(len(pids), len(paths))

    def test_parallel_failures(self):
        # A later case must reach stderr even while the first case is
        # still running. Its sibling's diagnostic must survive cancellation.
        started, reported = Event(), Event()

        class Errors(StringIO):
            def flush(self):
                reported.set()
                super().flush()

        def fail(*args, cwd):
            if args[-1] == "slow":
                started.set()
                self.assertTrue(reported.wait(timeout=5))
            else:
                self.assertTrue(started.wait(timeout=5))
            raise RuntimeError(f"{args[-1]} failed")

        errors = Errors()
        with patch.object(check, "run", fail), redirect_stderr(errors), \
                self.assertRaisesRegex(RuntimeError, "quick failed"):
            check.parallel_tests([("slow",), ("quick",)], 2)
        self.assertIn("quick failed", errors.getvalue())
        self.assertIn("slow failed", errors.getvalue())

    def test_prebuilt_imports(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            path = root / ".lake/build/lib/lean/Hence/Market.olean"
            path.parent.mkdir(parents=True)
            env = {"LEAN_PATH": str(path.parent.parent)}
            with patch.object(lake_build, "ROOT", root), \
                    patch.object(lake_build, "lean_environment", return_value=env) as resolve, \
                    patch.object(lake_build, "_locked") as locked:
                with lake_build.prebuilt_imports():
                    with self.assertRaises(FileNotFoundError):
                        lake_build.build("Hence.Market")
                    with self.assertRaises(ValueError):
                        lake_build.build("Hence../Market")
                    path.touch()
                    lake_build.build("Hence.Market")
                    locked.assert_not_called()
                    for arg in ("a.lean", "b.lean"):
                        lake_build.run(root, "env", "lean", "--trust=0", arg)
                        self.assertEqual(locked.call_args.args[0], ["lean", "--trust=0", arg])
                        self.assertEqual(locked.call_args.kwargs["env"], env)
                    self.assertEqual(locked.call_count, 2)
                resolve.assert_called_once_with(root)
                lake_build.build("Hence.Market")
                self.assertEqual(locked.call_args.args[0], ["lake", "build", "Hence.Market"])

    def test_auto_dependencies(self):
        import verify_auto
        import verify_fixed

        with TemporaryDirectory() as folder:
            root = Path(folder)
            lib = root / ".lake/build/lib/lean"
            with patch.object(lake_build, "ROOT", root), patch.object(verify_auto, "ROOT", root), \
                    patch.object(verify_auto, "WORK", root), patch.object(verify_fixed, "ROOT", root), \
                    patch.object(lake_build, "lean_environment") as resolve, \
                    patch.object(lake_build, "_locked") as locked:
                resolve.return_value = {"LEAN_PATH": str(root) + os.pathsep + str(lib)}
                with self.assertRaisesRegex(ValueError, "frozen Hence"), lake_build.prebuilt_imports():
                    self.fail("wrong LEAN_PATH accepted")
                resolve.return_value = {"LEAN_PATH": str(lib)}
                locked.return_value = subprocess.CompletedProcess([], 0, "{}", "")
                with lake_build.prebuilt_imports():
                    modules = (*verify_auto.SUPPORT, "Hence.IR.Auto.Export")
                    for name in modules:
                        path = lib.joinpath(*name.split(".")).with_suffix(".olean")
                        with self.assertRaises(FileNotFoundError):
                            verify_auto.parse(b"source")
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.touch()
                    locked.assert_not_called()
                    for raw in (b"first", b"second"):
                        self.assertEqual(verify_auto.parse(raw), {})
                        self.assertEqual(locked.call_args.args[0][:3], ["lean", "--run", "scripts/Auto.lean"])
                        self.assertEqual(locked.call_args.kwargs["env"], resolve.return_value)
                    self.assertEqual(locked.call_count, 2)
                    for args in [("build", "Certificate"), ("env", "lean"), ("env", "leanchecker")]:
                        verify_fixed.run(root / "package", *args)
                        self.assertEqual(locked.call_args.args[0], ["lake", *args])
                locked.return_value = subprocess.CompletedProcess([], 1, "", "build failed")
                with self.assertRaisesRegex(SystemExit, "build failed"):
                    verify_auto.parse(b"source")
                self.assertEqual(locked.call_args.args[0], ["lake", "build", *modules])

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
