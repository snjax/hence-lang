"""Fast tests of the release verifier's comparisons, without invoking the Lean build."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
from threading import Barrier
import unittest
from unittest.mock import Mock, call, patch

import check
import check_linked
import engine_suite
import liquidity_trace
import release
import trust_suite
import verify_release as verifier


MARKET_GAS = {"sellX(uint256,uint256)": 94551, "sellY(uint256,uint256)": 94562}


class BenchTools(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.work = self.root / ".work"
        self.cache = self.work / "bench"
        self.cache.mkdir(parents=True)
        self.tools = ("anvil", "solc", "solar", "lithe")
        pins = {name: ("local", release.sha(name.encode())) for name in self.tools}
        (self.root / "bench").mkdir()
        (self.root / "bench/toolchain.py").write_text(f"TOOLS = {pins!r}\n")
        (self.root / "scripts").mkdir()
        (self.root / "scripts/test_auto_select.py").touch()
        self.enterContext(patch.object(release, "ROOT", self.root))
        self.enterContext(patch.object(release, "WORK", self.work))
        self.enterContext(patch.dict(os.environ, FIXED_ANVIL="0"))
        for key in list(os.environ):
            if key.startswith("GIT_"):
                del os.environ[key]

    def test_trusted_build_and_replay_use_git_pins(self):
        # Exercise both clean git archives, with a small legacy trusted build.
        driver = self.root / "scripts/release.py"
        driver.write_text("""
import hashlib, json, shutil
from pathlib import Path

def build_artifacts(source, revision, **opts):
    tool = source / ".work/bench/anvil"
    assert Path(shutil.which("anvil")) == tool and not tool.is_symlink()
    assert list(tool.parent.iterdir()) == [tool] and tool.read_bytes() == b"anvil"
    out = source / "artifacts"
    (out / "Trusted").mkdir(parents=True)
    (out / "Trusted/manifest.json").write_bytes(b"{}")
    trusted = {"checks": "Trusted/manifest.json", "sha256": hashlib.sha256(b"{}").hexdigest()}
    (out / "manifest.json").write_text(json.dumps({"commit": revision, "trusted": trusted}))
""")
        for args in (["init", "-q"], ["add", "bench", "scripts"],
                     ["-c", "user.name=Test", "-c", "user.email=test@example.org",
                      "commit", "-qm", "pins", "--no-gpg-sign"]):
            subprocess.run(["git", *args], cwd=self.root, check=True)
        (self.root / "bench/toolchain.py").write_text("raise AssertionError('uncommitted')\n")
        (self.cache / "anvil").write_bytes(b"anvil")
        (self.cache / "other").write_bytes(b"ignore")
        build = runpy.run_path(str(driver))["build_artifacts"]
        with (redirect_stdout(io.StringIO()), patch("sys.argv", ["release.py", "--trusted"]),
              patch.object(release, "offline_reports"), patch.object(release, "build_artifacts", build)):
            release.main()
            archive, = (self.work / "releases").glob("*.tar.gz")
            subprocess.run(["tar", "-xzf", archive, "-C", self.root], check=True)
            bundle, = self.root.glob("hence-*")
            self.assertFalse((bundle / ".work").exists())
            verifier.verify(bundle, "HEAD", trusted=True)
            (self.cache / "anvil").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA256.*anvil"):
                verifier.verify(bundle, "HEAD", trusted=True)
            (self.cache / "anvil").unlink()
            with self.assertRaisesRegex(ValueError, "Missing.*anvil"):
                release.main()

    def test_extended_tools_and_cleanup(self):
        os.environ["FIXED_ANVIL"] = "1"
        for name in self.tools:
            (self.cache / name).write_text(name)
        source = self.root / "source"
        for folder in ("bench", "scripts"):
            shutil.copytree(self.root / folder, source / folder)
        path = os.environ["PATH"]
        with release.bench_tools(source, compiler_only=True):
            self.assertFalse((source / ".work").exists())
        with self.assertRaisesRegex(RuntimeError, "build failed"):
            with release.bench_tools(source, compiler_only=False):
                target = source / ".work/bench"
                self.assertEqual({p.name for p in target.iterdir()}, set(self.tools))
                raise RuntimeError("build failed")
        self.assertEqual(os.environ["PATH"], path)
        self.assertFalse(target.exists())


class Bundle(unittest.TestCase):
    revision = "a" * 40

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.files = {
            "Hence.lean": "import Hence.Token\n",
            "Hence/Token.lean": "namespace Token\nend Token\n",
            "scripts/check.py": "print('check')\n",
            "examples/liquidity/traders.json": '{"calls":[{"expect":58}]}\n',
            "artifacts/LiquidityTrace/LiquidityTrace.lean": "import Hence.Liquidity.HistoryWorld\n",
            "artifacts/LiquidityTrace/LiquidityReceipts.lean": "import LiquidityTrace\n",
            "artifacts/LiquidityTrace/receipts.json": '[{"data":"0x3a"}]\n',
            "artifacts/Token.abi.json": '[{"name":"transfer"}]\n',
            "artifacts/token.runtime.hex": "0x6001\n",
            "artifacts/token.creation.hex": "0x6002\n",
            "artifacts/Weighted/Certificate.lean": "import Hence\n",
            "artifacts/manifest.json": json.dumps({"commit": self.revision}),
        }
        for name, data in self.files.items():
            self.write(name, data)
        self.expected = release.inventory(self.root)
        self.original = {k: v for k, v in self.expected.items() if not k.startswith("artifacts/")}
        self.rehash()

    def write(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)

    def rehash(self):
        paths = sorted(p for p in self.root.rglob("*") if p.is_file() and p.name != "SHA256SUMS")
        # Recompute the full table exactly as the packager does.
        self.write("SHA256SUMS", "".join(
            f"{release.sha(p.read_bytes())}  {p.relative_to(self.root).as_posix()}\n" for p in paths))

    def check(self):
        files = verifier.snapshot(self.root)
        verifier.check_source(self.root, self.revision, files, self.original)
        verifier.compare("Rebuilt release", files, self.expected)

    def test_match(self):
        self.check()

    def test_unlisted(self):
        self.write("unlisted", "x")
        with self.assertRaisesRegex(ValueError, "SHA256SUMS"):
            self.check()

    def test_commit_is_selected_outside_the_bundle(self):
        self.write("artifacts/manifest.json", json.dumps({"commit": "b" * 40}))
        self.rehash()
        with self.assertRaisesRegex(ValueError, "commit"):
            self.check()

    def test_source_and_script_substitution(self):
        for name in ("Hence.lean", "scripts/check.py", "examples/liquidity/traders.json"):
            with self.subTest(name=name):
                self.write(name, "")
                self.rehash()
                with self.assertRaisesRegex(ValueError, "Git source: changed"):
                    self.check()
                self.write(name, self.files[name])

    def test_rehashed_artifacts(self):
        variants = {
            "Token.abi.json": '[{"name":"approve"}]\n',
            "token.creation.hex": "0x6003\n",
            "token.runtime.hex": "0x6003\n",
            "LiquidityTrace/LiquidityTrace.lean": "import Lean\n",
            "LiquidityTrace/LiquidityReceipts.lean": "import Lean\n",
            "LiquidityTrace/receipts.json": '[{"data":"0x3b"}]\n',
            "Weighted/Certificate.lean": "import Lean\n",
            "manifest.json": json.dumps({"commit": self.revision, "checks": []}),
        }
        for name, value in variants.items():
            with self.subTest(name=name):
                path = "artifacts/" + name
                self.write(path, value)
                self.rehash()
                with self.assertRaisesRegex(ValueError, f"Rebuilt release: changed {path}"):
                    self.check()
                self.write(path, self.files[path])

    def test_trace_export(self):
        self.write("scripts/LiquidityReceipts.lean.in", "")
        files = {Path(name).name: data for name, data in self.files.items()
                 if name.startswith("artifacts/LiquidityTrace/")}
        for name, data in files.items():
            self.write(".work/LiquidityTrace/" + name, data)
        evidence = [liquidity_trace.evidence(files)]
        for name in [None, *files]:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                if name is None:
                    info = release.export_trace(self.root, Path(tmp), evidence)
                    self.assertEqual(info["theorem"], "Hence.Liquidity.Trace.receipts")
                    self.assertEqual((Path(tmp) / info["receiptProof"]).read_text(), files["LiquidityReceipts.lean"])
                else:
                    key = ".work/LiquidityTrace/" + name
                    self.write(key, files[name] + " ")
                    with self.assertRaisesRegex(ValueError, "changed Liquidity"):
                        release.export_trace(self.root, Path(tmp), evidence)
                    self.write(key, files[name])

    def test_ledger_policy_export(self):
        label = "LedgerRestricted"
        engine, src = engine_suite.EXAMPLES[label]
        self.assertEqual(engine, "ledger")
        text = (engine_suite.ROOT / src).read_text()
        self.write(src, text)
        self.write("scripts/engine_suite.py", Path(engine_suite.__file__).read_text() +
                   f"\nEXAMPLES = {{{label!r}: ({engine!r}, {src!r})}}\n")
        files = {"LedgerBundle.lean": "#print axioms delivered\n#print axioms observed\n",
                 "source.hence": text, "abi.json": "[]", "plan.json": "{}",
                 "creation.hex": "0x01", "runtime.hex": "0x02", "manifest.json": "{}"}
        hashes = {n: release.sha(content.encode()) for n, content in files.items()}
        evidence = [f"Replayed {label}. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, content in files.items():
            self.write(f".work/{label}/{n}", content)
        with tempfile.TemporaryDirectory() as tmp:
            info = release.export_engines(self.root, Path(tmp), evidence)[label]
            self.assertEqual(info["source_sha256"], hashes["source.hence"])
            self.assertEqual(info["theorem"], "LedgerBundle.delivered")
            self.assertEqual(info["journal"], "LedgerBundle.observed")
            self.assertEqual((Path(tmp) / info["proof"]).read_text(), files["LedgerBundle.lean"])
        # Older packages with one audited root must not advertise the second one.
        old = "#print axioms delivered\n"
        self.write(f".work/{label}/LedgerBundle.lean", old)
        old_hash = {**hashes, "LedgerBundle.lean": release.sha(old.encode())}
        stale = [f"Replayed {label}. SHA256 " + json.dumps(old_hash, sort_keys=True)]
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "missing ledger journal"):
            release.export_engines(self.root, Path(tmp), stale)
        self.write(f".work/{label}/LedgerBundle.lean", files["LedgerBundle.lean"])
        # The ABI did not change. The approved policy did.
        self.write(src, text.replace("const cap = 100000", "const cap = 100001"))
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "source changed"):
            release.export_engines(self.root, Path(tmp), evidence)

    def test_engine_migrations(self):
        # Generate matching image evidence and a separate joint proof with
        # its own evidence. The pair must bind the actual exported inputs.
        label = "AutoTreasuryUpgrade"
        first, second = engine_suite.MIGRATIONS[label]
        examples = {k: engine_suite.EXAMPLES[k] for k in (first, second)}
        self.write("scripts/engine_suite.py", Path(engine_suite.__file__).read_text() +
                   f"\nEXAMPLES = {examples!r}\nMIGRATIONS = {{'{label}': ({first!r}, {second!r})}}\n")
        evidence, inputs = [], {}

        def record(name, files):
            hashes = {n: release.sha(text.encode()) for n, text in files.items()}
            evidence.append(f"Replayed {name}. SHA256 " + json.dumps(hashes, sort_keys=True))
            for n, text in files.items():
                self.write(f".work/{name}/{n}", text)

        for name, (_, src) in examples.items():
            self.write(src, name)
            abi = [{"type": "constructor", "inputs": [{"type": "address"}, {"type": "uint256"}]}]
            files = {"AutoProof.lean": "-- " + name, "abi.json": json.dumps(abi),
                     "source.hence": name, "plan.json": "{}", "creation.hex": "0x01", "runtime.hex": "0x02"}
            files["manifest.json"] = json.dumps({k: release.sha(v.encode()) for k, v in files.items()})
            inputs[name] = release.sha(files["manifest.json"].encode())
            record(name, files)
        joint = {"Upgrade.lean": "-- joint", "pair.json": json.dumps(inputs, sort_keys=True) + "\n"}
        record(label, joint)

        def export(mutated=False):
            with tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp)
                images = release.export_engines(self.root, target, evidence)
                self.assertEqual(images[first]["creation"]["append"],
                                 {"types": ["address", "uint256"], "encoding": "ABI", "bytes": 64})
                if mutated:
                    (target / first / "manifest.json").write_text("{}")
                info = release.export_engine_upgrades(self.root, target, evidence)[label]
                self.assertEqual((info["before"], info["after"]), (first, second))
                self.assertEqual(info["theorem"], "Hence.AutoUpgrade.verified")
                self.assertEqual((target / info["proof"]).read_text(), joint["Upgrade.lean"])
        export()
        with self.assertRaisesRegex(ValueError, "does not bind"):
            export(mutated=True)
        for name, text in joint.items():
            path = f".work/{label}/{name}"
            self.write(path, text + " ")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, f"Unexpected {label}"):
                export()
            self.write(path, text)
        evidence.pop()
        with self.assertRaisesRegex(ValueError, f"Unexpected {label}"):
            export()

    def test_retention_policy_bound_to_pair(self):
        self.assertEqual(engine_suite.RETENTION["AutoReserveExtension"], "behavior")
        self.assertEqual(engine_suite.RETENTION["AutoReserveUpgrade"], "abi")
        for label, policy in engine_suite.RETENTION.items():
            with self.subTest(label=label), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                first, second = engine_suite.MIGRATIONS[label]
                target, work = root / "target", root / ".work"
                for name in (first, second):
                    for parent in (target, work):
                        (parent / name).mkdir(parents=True)
                        (parent / name / "manifest.json").write_text(name)
                (root / "scripts").mkdir()
                suite = root / "scripts/engine_suite.py"
                table = {label: (first, second)}
                def command(args, **kwargs):
                    self.assertIn("--keep-" + policy, args)
                    Path(args[args.index("--out") + 1]).write_text("-- checked")
                evidence = io.StringIO()
                with patch.object(engine_suite, "WORK", work), patch.object(
                        engine_suite.subprocess, "run", side_effect=command), \
                        redirect_stdout(evidence):
                    engine_suite.migration(label, first, second)
                def export(mode):
                    suite.write_text(f"MIGRATIONS = {table!r}\nRETENTION = {{'{label}': '{mode}'}}\n")
                    return release.export_engine_upgrades(root, target, evidence.getvalue().splitlines())[label]
                info = export(policy)
                self.assertEqual(info["retention"], policy)
                self.assertEqual("runtimeRule" in info, policy == "behavior")
                for file in (target / label).iterdir():
                    file.unlink()
                (target / label).rmdir()
                with self.assertRaisesRegex(ValueError, "does not bind"):
                    export("abi" if policy == "behavior" else "behavior")

    def test_layout_build_order(self):
        order = list(engine_suite.EXAMPLES)
        for first, second in engine_suite.MIGRATIONS.values():
            self.assertLess(order.index(first), order.index(second))
            self.assertEqual(engine_suite.EXAMPLES[first][0], "auto")
            self.assertEqual(engine_suite.EXAMPLES[second][0], "auto")

    def test_engine_packages(self):
        # Put upgrades first to ensure that the layout dependencies determine order.
        examples = dict(reversed(engine_suite.EXAMPLES.items()))
        parents = {second: first for first, second in engine_suite.MIGRATIONS.values()}
        work = self.root / ".work"
        roots = examples.keys() - parents.keys()
        self.assertEqual((len(roots), len(parents)), (23, 4))
        self.assertEqual(examples["Grant"], ("auto", "examples/auto/Grant.hence"))
        initial = [name for name in examples if name in roots][:2]
        rendezvous = Barrier(2, timeout=10)
        fresh = {}

        def build(args, **kwargs):
            folder = args[args.index("--out") + 1] if "--out" in args else args[5]
            label = folder.name
            fresh[label] = folder.parent
            self.assertEqual(folder.parent.parent, work)
            if label in parents:
                self.assertTrue(all((work / name).is_dir() for name in roots))
                self.assertEqual(args[-2:], ["--layout-from", work / parents[label]])
            else:
                self.assertNotIn("--layout-from", args)
                if label in initial:
                    rendezvous.wait()
            folder.mkdir()
            for name in engine_suite.files(examples[label][0]):
                (folder / name).write_text(label)
            return subprocess.CompletedProcess(args, 0, stdout="diagnostic")

        with patch.object(engine_suite, "WORK", work), patch.object(engine_suite, "EXAMPLES", examples), \
                patch.object(check, "lean_workers", return_value=2), patch("subprocess.run", build), \
                patch("sys.stdout", new_callable=io.StringIO) as output:
            engine_suite.packages()
        self.assertEqual(fresh.keys(), examples.keys())
        self.assertEqual(len(set(fresh.values())), len(examples))
        self.assertEqual({p.name for p in work.iterdir()}, examples.keys())
        self.assertCountEqual([row.removeprefix("Replayed ").split(".")[0] for row in output.getvalue().splitlines()
                               if row.startswith("Replayed ")], examples)

    def test_engine_failure_blocks_upgrade(self):
        first, second = next(iter(engine_suite.MIGRATIONS.values()))
        work = self.root / ".work"
        (work / first).mkdir(parents=True)  # A stale layout must not unblock the child.
        with patch.object(engine_suite, "WORK", work), patch.object(engine_suite, "run") as run:
            run.side_effect = RuntimeError("failed replay")
            with self.assertRaisesRegex(RuntimeError, "failed replay"):
                engine_suite.packages()
            self.assertNotIn(second, [call.args[0] for call in run.call_args_list])

    def test_engine_parallelism_limits(self):
        for lean, replay, allowed in (("1", "5", 2), ("3", "1", 2), ("3", "5", 1)):
            with self.subTest(lean=lean, replay=replay, allowed=allowed), \
                    patch.dict(os.environ, LEAN_NUM_THREADS=lean, HENCE_REPLAY_THREADS=replay), \
                    patch("fixed_views.workers", return_value=allowed), \
                    patch.object(engine_suite, "WORK", self.root), patch.object(engine_suite, "run"), \
                    patch.object(engine_suite, "ThreadPoolExecutor", wraps=engine_suite.ThreadPoolExecutor) as pool:
                engine_suite.packages()
                pool.assert_called_once_with(max_workers=1)

    def test_migration_export(self):
        names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade")
        files = {n + ".lean": f"-- {n}\n" for n in names}
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed SumUpgrade. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/SumUpgrade/" + n, text)
        for n in [None, *files]:
            with self.subTest(name=n), tempfile.TemporaryDirectory() as tmp:
                if n is None:
                    info = release.export_upgrade(self.root, Path(tmp), evidence)
                    self.assertEqual(info["theorem"], "Hence.upgradeChecked")
                    self.assertEqual((Path(tmp) / info["proof"]).read_text(), files["Upgrade.lean"])
                else:
                    key = ".work/SumUpgrade/" + n
                    self.write(key, files[n] + " ")
                    with self.assertRaisesRegex(ValueError, "Unexpected SumUpgrade proof"):
                        release.export_upgrade(self.root, Path(tmp), evidence)
                    self.write(key, files[n])
        self.write(".work/SumUpgrade/Another.lean", "")
        with self.assertRaisesRegex(ValueError, "Incomplete SumUpgrade proof"):
            release.export_upgrade(self.root, self.root / "artifacts", evidence)

    def test_placement_export(self):
        methods = ("average", "difference", "total", "ratio")
        self.write("scripts/check.py", 'run("scripts/place.py", "--sender")')
        files = {"Certificate.lean":"-- proof", "abi.json":"[]", "library-meter.json":"{}", "plan.json":"{}",
                 "meter.json":json.dumps({"target":"0x5fbdb2315678afecb367f032d93f642f64180aa3",
                                          "method":"ratio"}),
                 **{kind+"-"+role+".hex":"60" for kind in ("static","inline","library")
                    for role in ("runtime","creation")},
                 **{"library-inline-"+n+".hex":"01" for n in methods}}
        evidence = ["Replayed Ratio. SHA256 " + json.dumps(
            {n:release.sha(text.encode()) for n,text in files.items()}, sort_keys=True)]
        for n,text in files.items():
            self.write(".work/Ratio/"+n,text)
        with tempfile.TemporaryDirectory() as tmp:
            image = release.export_placement(self.root, Path(tmp), evidence)
            self.assertEqual(image["static"]["runtime"]["bytes"], 1)
            self.assertEqual(image["plan"], "Ratio/plan.json")
        for n,text in files.items():
            self.write(".work/Ratio/"+n,text+" ")
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Unexpected Ratio proof"):
                release.export_placement(self.root, self.root / "artifacts", evidence)
            self.write(".work/Ratio/"+n,text)

    def test_pricing_export(self):
        plan = {"sender":"0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266","nonce":0,
                "library":"0x5fbdb2315678afecb367f032d93f642f64180aa3",
                "client":"0xe7f1725e7734ce288f8367e1bb143e90bb3f0512"}
        files = {"Certificate.lean":"-- proof", "plan.json":json.dumps(plan),
                 "meter.json":json.dumps({"assumed":False, "target":plan["library"]}),
                 "abi.json":"[]", "library-abi.json":"[]", "library-meter.json":"{}",
                 **{prefix+x+".hex":"01" for prefix in ("","library-") for x in ("runtime","creation")},
                 **{"library-inline-"+x+".hex":"02" for x in ("average","difference","total","ratio")}}
        evidence = ["Replayed Pricing. SHA256 " + json.dumps(
            {n:release.sha(text.encode()) for n,text in files.items()},sort_keys=True)]
        for n,text in files.items():
            self.write(".work/Pricing/"+n,text)
        with tempfile.TemporaryDirectory() as tmp:
            image = release.export_oracle(self.root, Path(tmp), evidence, "Pricing")
            self.assertEqual(image["mode"], "certified")
            self.assertEqual(image["library"]["runtime"]["bytes"], 1)
            self.assertEqual(image["theorem"], "Hence.Certificates.Adapter.program")
        for n,text in files.items():
            self.write(".work/Pricing/"+n,text+" ")
            with self.subTest(name=n), self.assertRaisesRegex(ValueError,"Unexpected Pricing proof"):
                release.export_oracle(self.root, self.root / "artifacts", evidence, "Pricing")
            self.write(".work/Pricing/"+n,text)

    def test_three_pool_gas_export(self):
        self.write("backend/token.runtime.hex", "0x02\n")
        self.write("backend/curve_lp.runtime.hex", "03")
        images = {role: {"bytes": 1, "sha256": release.sha(bytes([i]))}
                  for i, role in enumerate(("client", "coin", "lp"), start=1)}
        pool = {"runtime": dict(images["client"], file="ThreePool/runtime.hex"), "abi": "abi.json"}
        abi = [{"name": f"f{i}", "type": "function", "inputs": [{"type": "uint256"}]} for i in range(38)]
        rows = [{"signature": m["name"] + "(uint256)", "status": "conditional", "frame": 2000} for m in abi]
        report = {"images": images, "format": "hence-three-pool-gas-v3", "methods": rows,
                  "basis": {"entryRule": "ThreePoolGas.entryFee_eq"}}

        def export(data, tamper=False):
            raw = json.dumps(data)
            evidence = ["Replayed ThreePoolGas. SHA256 " + json.dumps({"report.json": release.sha(raw.encode())})]
            self.write(".work/ThreePoolGas/report.json", raw + (" " if tamper else ""))
            with tempfile.TemporaryDirectory() as tmp:
                target = Path(tmp)
                (target / pool["abi"]).write_text(json.dumps(abi))
                info = release.export_three_pool_gas(self.root, target, evidence, pool)
                self.assertEqual(info["methods"], len(abi))
                self.assertEqual(info["sha256"], release.sha((target / info["file"]).read_bytes()))
                self.assertEqual(json.loads((target / info["file"]).read_bytes()), data)

        export(report)
        with self.assertRaisesRegex(ValueError, "Unexpected ThreePoolGas proof"):
            export(report, tamper=True)
        for role in images:
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, "bytecode mismatch"):
                export(dict(report, images={**images, role: {}}))
        for bad in (rows[:-1], rows[::-1], [dict(rows[0], frame=None), *rows[1:]],
                    [dict(rows[0], status="unknown"), *rows[1:]]):
            with self.assertRaisesRegex(ValueError, "Incomplete ThreePoolGas coverage"):
                export(dict(report, methods=bad))

    def three_pool_fixture(self):
        texts = ("Contract.lean", "Assets.lean", "Liquidity.lean", "State.lean", "Math.lean", "Public.hence", "ThreePool.hence")
        loops = ("Invariant.hence", "Reserve.hence")
        files = {"abi.json": "[]", "creation.hex": "0x6001\n", "runtime.hex": "0x01\n",
                 **{k: "model " + k for k in (*texts, *loops)}}
        for key, text in files.items():
            self.write(".work/ThreePool/" + key, text)
            if key in loops:
                self.write("examples/checked/solvers/" + key, text)
            if key in texts:
                self.write("Hence/DSL/ThreePool/" + key, text)
        hashes = {k: release.sha(v.encode()) for k, v in files.items()}
        evidence = ["Replayed ThreePool. SHA256 " + json.dumps(hashes, sort_keys=True)]
        return texts, loops, files, evidence

    def test_linked_three_pool_journals(self):
        _, _, files, evidence = self.three_pool_fixture()
        self.write("scripts/check.py", f"print({evidence[0]!r})\nprint('Replayed 1 local modules')\n")
        peers = {"curve_lp.runtime.hex": "01\n", "token.runtime.hex": "02\n"}
        for name, text in peers.items():
            self.write("backend/" + name, text)
        scripts = [f"scripts/test_three_pool_{case}.py" for case in ("queries", "empty", "owner")]
        original = self.root / ".work/ThreePool"
        seen = []

        def inspect(cmd, *, cwd, check):
            self.assertTrue(check)
            self.assertEqual(cwd, self.root)
            self.assertEqual(cmd[:2], [release.sys.executable, "-B"])
            script, package = cmd[2:]
            self.assertNotEqual(package, original)
            self.assertEqual({p.name: p.read_text() for p in package.iterdir()}, files | peers)
            seen.append((script, package))

        with (redirect_stdout(io.StringIO()), patch.object(release, "verify_linkers", return_value=[]),
              patch.object(release.subprocess, "run", side_effect=inspect) as run):
            for script in scripts[:-1]:
                self.write(script, "")
            release.verify_source(self.root, linked=True)  # Earlier revision
            self.write(scripts[-1], "")
            release.verify_source(self.root)
            run.assert_not_called()
            release.verify_source(self.root, linked=True)
            self.assertEqual([script for script, _ in seen], scripts)
            self.assertEqual(len({package for _, package in seen}), 1)
            self.assertFalse(seen[0][1].exists())
            seen.clear()
            for case in ("exhaustion", "child_gas", "payout_gas"):
                scripts.append(f"scripts/test_three_pool_{case}.py")
                self.write(scripts[-1], "")
            release.verify_source(self.root, linked=True)
            self.assertEqual([script for script, _ in seen], scripts)
            run.side_effect = subprocess.CalledProcessError(1, scripts[0])
            with self.assertRaises(subprocess.CalledProcessError):
                release.verify_source(self.root, linked=True)
        self.assertEqual({p.name: p.read_text() for p in original.iterdir()}, files)

    def test_three_pool_export(self):
        texts, loops, files, evidence = self.three_pool_fixture()
        with tempfile.TemporaryDirectory() as tmp:
            image = release.export_three_pool(self.root, Path(tmp), evidence)
            self.assertEqual(image["runtime"]["sha256"], release.sha(bytes([1])))
            self.assertEqual(image["creation"]["file"], "ThreePool/creation.hex")
            self.assertEqual(image["sources"], ["ThreePool/" + k for k in (*texts, *loops)])
        for key, text in files.items():
            self.write(".work/ThreePool/" + key, text + " ")
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Unexpected ThreePool proof"):
                release.export_three_pool(self.root, self.root / "artifacts", evidence)
            self.write(".work/ThreePool/" + key, text)
        self.write("examples/checked/solvers/Reserve.hence", "changed")
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "ThreePool recurrence changed"):
            release.export_three_pool(self.root, Path(tmp), evidence)
        self.write("Hence/DSL/ThreePool/Math.lean", "changed")
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "ThreePool source changed"):
            release.export_three_pool(self.root, Path(tmp), evidence)

    def test_market_export(self):
        files = {"abi.json": "[]", "creation.hex": "0x6001\n", "runtime.hex": "0x01\n",
                 "LiquidityToken.hence": "LP", "Exchange.hence": "Base", "ExchangeActions.hence": "Full"}
        for key, text in files.items():
            self.write(".work/Market/" + key, text)
            if key.endswith(".hence"):
                self.write("examples/historical/" + key, text)
            elif key.endswith(".hex"):
                self.write("backend/market." + key, text[2:])
        hashes = {k: release.sha(v.encode()) for k, v in files.items()}
        evidence = ["Replayed Market. SHA256 " + json.dumps(hashes, sort_keys=True)]
        with tempfile.TemporaryDirectory() as tmp:
            image = release.export_market(self.root, Path(tmp), evidence)
            self.assertEqual(image["runtime"]["bytes"], 1)
            self.assertEqual(image["creation"]["file"], "Market/creation.hex")
        for key, text in files.items():
            self.write(".work/Market/" + key, text + " ")
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "Unexpected Market proof"):
                release.export_market(self.root, self.root / "artifacts", evidence)
            self.write(".work/Market/" + key, text)
        for key, msg in [("examples/historical/Exchange.hence", "source"), ("backend/market.runtime.hex", "image")]:
            old = (self.root / key).read_text()
            self.write(key, "ff")
            with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, f"Market {msg} changed"):
                release.export_market(self.root, Path(tmp), evidence)
            self.write(key, old)

    def test_library_export(self):
        names = ("average", "difference", "total", "ratio")
        files = {"creation.hex":"6001", "runtime.hex":"01", "Certificate.lean":"-- proof",
                 "meter.json":"{}", "abi.json":"[]", **{f"inline-{n}.hex":"02" for n in names}}
        hashes = {n:release.sha(text.encode()) for n,text in files.items()}
        evidence = ["Replayed PoolMath. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n,text in files.items():
            self.write(".work/PoolMath/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            image = release.export_library(self.root, Path(tmp), evidence)
            self.assertEqual(set(image["fragments"]), set(names))
            self.assertEqual(image["runtime"]["bytes"], 1)
        for n,text in files.items():
            key = ".work/PoolMath/" + n
            self.write(key,text+" ")
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Unexpected PoolMath proof"):
                release.export_library(self.root, self.root / "artifacts", evidence)
            self.write(key,text)

        relative = ["Replayed PoolMath --relative. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/RelativeMath/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            for label, wrong in (("PoolMath", relative), ("RelativeMath", evidence)):
                with self.subTest(label=label), self.assertRaisesRegex(ValueError, f"Unexpected {label} proof"):
                    release.export_library(self.root, Path(tmp), wrong, label)
            image = release.export_library(self.root, Path(tmp), relative, "RelativeMath")
            self.assertEqual(image["runtime"]["file"], "RelativeMath/runtime.hex")

    def test_proxy_export(self):
        names = ("Spec1", "Spec2", "Witness1", "Witness2", "Required", "Upgrade", "Placement", "Plan")
        files = {n + ".lean": f"-- {n}\n" for n in names}
        files.update({n: "{}" for n in ("plan.json", "Implementations.abi.json", "Proxy.abi.json")})
        for role in ("First", "Second", "Proxy"):
            for kind in ("creation", "runtime"):
                files[f"{role}.{kind}.hex"] = "00"
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed SumProxy. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/SumProxy/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            info = release.export_proxy(self.root, Path(tmp), evidence)
            self.assertEqual(info["theorem"], "Hence.AccountBundle.prepared")
            for n, text in files.items():
                self.assertEqual((Path(tmp) / "SumProxy" / n).read_text(), text)
        for n in files:
            key = ".work/SumProxy/" + n
            self.write(key, files[n] + " ")
            with self.subTest(name=n), self.assertRaisesRegex(ValueError, "Unexpected SumProxy proof"):
                release.export_proxy(self.root, self.root / "artifacts", evidence)
            self.write(key, files[n])

    def test_flash_allowance_export(self):
        files = {"creation.hex": "6001", "runtime.hex": "01", "scenario.json": "{}", "Certificate.lean": ""}
        hashes = {n: release.sha(text.encode()) for n, text in files.items()}
        evidence = ["Replayed FlashAllowance. SHA256 " + json.dumps(hashes, sort_keys=True)]
        for n, text in files.items():
            self.write(".work/FlashAllowance/" + n, text)
        with tempfile.TemporaryDirectory() as tmp:
            info = release.export_allowance(self.root, Path(tmp), evidence)
            self.assertEqual(info["theorem"], "Hence.Flash.Allowance.delivered")
            self.assertEqual(info["creation"]["sha256"], release.sha(bytes.fromhex("6001")))
            self.assertEqual(info["runtime"]["bytes"], 1)
        for name in files:
            self.write(".work/FlashAllowance/" + name, files[name] + " ")
            with self.assertRaisesRegex(ValueError, "Unexpected FlashAllowance proof"):
                release.export_allowance(self.root, self.root / "artifacts", evidence)
            self.write(".work/FlashAllowance/" + name, files[name])

    def test_linked_commands(self):
        for name in release.PROFILES:
            target = self.root / ("Linked" + name)
            generate, smoke = check_linked.commands(name, target, False)
            verify, _ = check_linked.commands(name, target, True)
            if name in ("V1", "Liquidity", "Stable"):
                self.assertEqual(generate[:2], ["scripts/pool_project.py",
                                 f"examples/pools/projects/Full{name}.hence"])
                self.assertEqual(verify[:2], generate[:2])
            self.assertIn(target, generate)
            self.assertIn(target, smoke)
            self.assertIn(target, verify)
            self.assertNotIn("--check", generate)
            self.assertTrue("--check" in verify or verify[0] in ("scripts/verify_link.py", "scripts/verify_token_proxy.py"))
            with patch.object(check_linked, "run", side_effect=ValueError("replay failed")) as run:
                with self.assertRaisesRegex(ValueError, "replay failed"):
                    check_linked.check_profile(name, self.root, False, True)
                run.assert_called_once_with(*generate)

    def test_explicit_trust(self):
        with self.assertRaisesRegex(ValueError, "--trusted"):
            verifier.check_source(self.root, self.revision, verifier.snapshot(self.root), self.original, trusted=True)
        self.write("artifacts/manifest.json", json.dumps({
            "commit": self.revision, "trusted": {}, "compilerOnly": True}))
        self.rehash()
        files = verifier.snapshot(self.root)
        with self.assertRaisesRegex(ValueError, "--trusted"):
            self.check()
        with self.assertRaisesRegex(ValueError, "--compiler-only"):
            verifier.check_source(self.root, self.revision, files, self.original, trusted=True)
        verifier.check_source(self.root, self.revision, files, self.original, trusted=True, compiler_only=True)

    def test_compiler_manifest_format_follows_pinned_suite(self):
        # Old --revision targets must retain their original, byte-identical wrapper.
        scopes = (
                "Scalar compiler certificate suite",
                "Scalar and certified peer compiler certificate suite",
                "Scalar, Fixed and certified peer compiler certificate suite",
                "Scalar, Fixed, certified peer and linked Fixed compiler certificate suite",
                "Scalar, Fixed, certified peer, linked and conditional Fixed compiler certificate suite",
                "Scalar, Fixed, certified peer, getter, conditional bound and ERC20 link certificate suite",
                "Compiler certificates including two-sided exchange rounding bounds and ERC20 calls",
                "Compiler certificates including exchange inputs, reserve limits, rounding and ERC20 calls",
                "Compiler certificates including ordered ERC20 calls, swap limits and rounding bounds",
                "Compiler certificates including ordered ERC20 effects, swap limits and rounding bounds",
                "Compiler certificates including all mutable ERC20 requests and final tracked balances",
                "Compiler certificates including ERC20 state changes and entry-state getter values",
                "Compiler certificates including independent Product rules and ERC20 values and effects",
                "Compiler certificates including ERC20 effects, getter values and frame-entry gas bounds",
                "Compiler certificates including mixed provider roles and observed child state transitions",
                "Compiler certificates including interleaved ERC20 reads, transfers and token history",
                "Compiler certificates including ERC20 token history, DSL dialogues and two-sided measured product bounds",
                "Compiler certificates including distinct deployed token addresses and two-sided measured product bounds",
                "Compiler certificates including distinct deployed tokens, product bounds and sender separation on success",
                "Compiler certificates including both funded measured swaps, ERC20 histories and product bounds",
                "Compiler certificates including measured swaps and proportional liquidity with three linked tokens",
                "Compiler certificates including measured swaps and proportional liquidity with external and internal shares",
        )
        self.assertEqual(len(scopes), release.TRUSTED_FORMAT)
        self.assertEqual(set(release.COMPILER_SCOPES), {2, *release.FIXED_BY_VERSION})
        for version, scope in enumerate(scopes, start=1):
            source = self.root / f"revision{version}"
            source.mkdir()
            (source / "lean-toolchain").write_text("toolchain")
            payload = {"composition": {}}
            if version >= 2:
                payload.update(format=version, composition={"CertifiedPeer": {}})
            if version >= 3:
                payload["fixed"] = {"Settings-native": {}, "Bounds-z3": {}, "Bounds-cvc5": {}}
            if version >= 4:
                payload["fixed"].update({"CountCache-native": {}, "Count-native": {}})
                payload["composition"]["FixedLink"] = {}
            if version >= 5:
                payload["composition"]["FixedAssumed"] = {}
            if version >= 6:
                payload["fixed"]["Collection-native"] = {}
                payload["composition"]["TokenLink"] = {}
            if version >= 7:
                payload["composition"]["Product"] = {}
            if version >= 15:
                payload["fixed"]["Portfolio-native"] = {}
                payload["composition"]["FixedRoles"] = {}
            if version >= 16:
                name = "DistinctMarket" if version >= 18 else "MeasuredMarket"
                payload["fixed"][name + "-native"] = {}
                market = payload["composition"][name] = {"history": "Timed.TokenHistory"}
            if version >= 17:
                market.update(dialogue="Timed.DialogueHistory", products=release.market_products())
            if version >= 18:
                market["distinct"] = [dict(property="Timed.DeployedApart", left="coinX", right="coinY")]
            if version >= 19:
                market.update(senderOnSuccess="f.sender ≠ f.owner", assumptions=release.Market(version).assumptions)
            if version >= 20:
                market.update(frameGas=MARKET_GAS, funding=release.FRAME_FUNDING)
            pools = {}
            if version >= 21:
                pools["LiquidityMarket"] = {"files": {}, "liquidity": [1, 2]}
            if version >= 22:
                pools["PoolShares"] = {"files": {}, "liquidity": [1, 2], "seed": {"method": "seed"}}
            payload["composition"].update(pools)

            def suite(cmd, cwd, check):
                self.assertEqual(cwd, source)
                self.assertTrue(check)
                self.assertEqual(cmd[-2], "scripts/trust_suite.py")
                cmd[-1].mkdir()
                release.dump(cmd[-1] / "manifest.json", payload)

            with patch.object(release.subprocess, "run", side_effect=suite), \
                    patch("liquidity_bundle.record", side_effect=lambda root, src, key: pools[key]) as record:
                if version >= 17:
                    required = [("dialogue", "dialogue history"), ("products", "product histories")]
                    if version >= 18:
                        required.append(("distinct", "DeployedApart"))
                    if version >= 19:
                        required.extend([("senderOnSuccess", "sender guarantee"), ("assumptions", "sender guarantee")])
                    if version >= 20:
                        required.extend([("frameGas", "frame schedule"), ("funding", "frame schedule")])
                    for field, message in required:
                        with self.subTest(version=version, field=field), patch.dict(market):
                            if field == "products":
                                market[field] = market[field][:1]
                            elif field == "assumptions":
                                market[field] = release.Market(18).assumptions
                            else:
                                del market[field]
                            with self.assertRaisesRegex(ValueError, name + " " + message):
                                release.build_artifacts(source, self.revision, trusted=True, compiler_only=True)
                        source = self.root / f"revision{version}-with-{field}"
                        source.mkdir()
                        (source / "lean-toolchain").write_text("toolchain")
                release.build_artifacts(source, self.revision, trusted=True, compiler_only=True)
                self.assertEqual(record.call_args_list,
                                 [call(source / "artifacts/Trusted", source, pool) for pool in pools])
            manifest = json.loads((source / "artifacts/manifest.json").read_bytes())
            self.assertEqual(manifest["scope"], scope)
            self.assertNotIn("sharePool", manifest)
            self.assertEqual(manifest["trusted"].get("format"), None if version == 1 else version)
            self.assertEqual(manifest["trusted"]["sha256"],
                             verifier.digest(source / "artifacts/Trusted/manifest.json"))

            if version == release.TRUSTED_FORMAT:
                for extension, project in ((1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 4)):
                    suffix = release.SHARE_POOL_SCOPES[extension]
                    source = self.root / f"with-pairs-{extension}-{project}"
                    (source / "scripts").mkdir(parents=True)
                    for path in release.MARKET_PROJECT_SOURCES.values():
                        spec = source / path
                        spec.parent.mkdir(parents=True, exist_ok=True)
                        spec.touch()
                    marker = f"MARKET_PROJECT_FORMAT = {project}\n" if project else ""
                    (source / "scripts/release.py").write_text(f"SHARE_POOL_FORMAT = {extension}\n" + marker)
                    (source / "lean-toolchain").write_text("toolchain")
                    with patch.object(release.subprocess, "run", side_effect=suite), \
                            patch("liquidity_bundle.record", side_effect=lambda root, src, key: pools[key]), \
                            patch.object(release, "build_market_project", return_value={"format": project}) as market_build, \
                            patch.object(release, "build_share_pool", return_value={"format": extension}) as build:
                        release.build_artifacts(source, self.revision, trusted=True, compiler_only=True)
                    build.assert_called_once_with(source, source / "artifacts/SharePool", extension)
                    manifest = json.loads((source / "artifacts/manifest.json").read_bytes())
                    if project:
                        name = "MarketProfiled" if project == 1 else "MarketReplay"
                        market_build.assert_called_once_with(source, source / "artifacts" / name, project)
                        self.assertEqual(manifest["marketProject"], {"format": project})
                        suffix += release.MARKET_PROJECT_SCOPES[project]
                    else:
                        market_build.assert_not_called()
                        self.assertNotIn("marketProject", manifest)
                    self.assertEqual(manifest["scope"], scope + suffix)
                    self.assertEqual(manifest["sharePool"], {"format": extension})

    def test_market_project_release(self):
        self.market_package(1)

    def test_market_replay_release(self):
        self.assertEqual(release.MARKET_PROJECT_FORMAT, 4)
        self.assertEqual(release.MARKET_PROJECT_SOURCE, "examples/fixed/MarketReplay.json")
        self.market_package(2)

    def test_market_network_release(self):
        self.market_package(3)

    def test_market_settlement_release(self):
        self.market_package(4)

    def project_fixture(self, folder, plan):
        import fixed_pair_link
        from test_fixed_pair_variants import inputs

        items = []
        for path, key, (_, _, files) in zip(plan.paths, ("client", "provider1"), inputs(), strict=True):
            (folder / key).mkdir(parents=True)
            files.setdefault("assumptions.json", "{}")
            for name, text in files.items():
                if name != "Certificate.lean":
                    (folder / key / name).write_text(text)
            items.append((path.read_text(), path.stem, files))
        _, spec, proof, binding, _ = fixed_pair_link.assemble(
            items, plan.rules.tokens, plan.indices, "native", [], rules=plan.rules, observed=plan.history,
            requests=plan.requests, peer_requests=plan.peer_requests)
        return spec + proof + binding

    def test_pool_general_settlement(self):
        import fixed_project

        plan = fixed_project.read(release.ROOT / "examples/fixed/Pool.json")
        proof = self.project_fixture(self.root, plan)
        obligations = release.project_settlement(self.root, plan, proof)
        self.assertEqual(obligations["GeneralSettlement.Batch.Asset.MixedHistory"], 5)
        for original, changed in [(".manual true", "(.scoped clientInputs) true"),
                                  ("(Asset.Exchange 997 1000)", "(Asset.Exchange 998 1000)"),
                                  ("mixedProvider1General rd1", "mixedProvider1 rd1")]:
            with self.assertRaisesRegex(ValueError, "GeneralSettlement"):
                release.project_settlement(self.root, plan, proof.replace(original, changed, 1))

    def market_package(self, version):
        import fixed_pair_scope
        import fixed_project

        pinned = dict(TRUSTED_FORMAT=22, SHARE_POOL_FORMAT=2, MARKET_PROJECT_FORMAT=version)
        scope = release.COMPILER_SCOPES[22] + release.SHARE_POOL_LINKED_SCOPE
        spec = self.root / release.MARKET_PROJECT_SOURCES[version]
        folder = self.root / "artifacts" / spec.stem
        if version == 1:
            self.assertEqual(release.market_project_format(pinned, self.root), 0)
        else:
            with self.assertRaisesRegex(ValueError, "Missing MarketReplay"):
                release.market_project_format(pinned, self.root)
        for bad in (True, "1", 5):
            with self.assertRaisesRegex(ValueError, "Unsupported market project"):
                release.market_project_format(dict(MARKET_PROJECT_FORMAT=bad), self.root)
        inputs = [f"examples/fixed/{name}" for name in
                  (spec.name, "LiquidityMarket.lean", "Token.lean", "LiquidityMarket.peers.rules")]
        if version == 1:
            inputs.append("examples/fixed/LiquidityInterleave.scope.json")
        else:
            inputs.extend(f"bench/results/project_market/{name}" for name in
                          ("history.jsonl", "guided/gas.tsv", "holdout/history.jsonl", "holdout/gas.tsv"))
        for name in inputs:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(release.ROOT / name, self.root / name)
        self.assertEqual(release.market_project_format({}, self.root), 0)
        self.assertEqual(release.market_project_format(pinned, self.root), version)
        plan = fixed_project.read(spec)
        images, lines = {}, []
        if version >= 4:
            statement = self.project_fixture(folder, plan)
        for i, key in enumerate(("client", "provider1")):
            if version < 4:
                (folder / key).mkdir(parents=True)
                release.dump(folder / key / "abi.json", [])
                release.dump(folder / key / "assumptions.json", {})
            path = plan.paths[i]
            image = images[key] = dict(contract=path.stem, sourceSHA256=release.sha(path.read_bytes()))
            for part, prefix, code in (("creation", "init", bytes([1, i])), ("runtime", "image", bytes([i]))):
                if version >= 4:
                    code = bytes.fromhex((folder / key / (part + ".hex")).read_text())
                image[part] = dict(bytes=len(code), sha256=release.sha(code))
                (folder / key / (part + ".hex")).write_text(code.hex())
                lines.append(f"def {prefix}{i} : Bytes := {list(code)}")
        info = dict(trust="native", roles=plan.roles, images=images, compilerOptions=plan.profiles,
                    distinct=plan.rules.distinct, product=plan.rules.products, liquidity=plan.rules.liquidity,
                    clientScopeRequests=0, peerScopeRequests=8 if version == 1 else 139)
        lines.append(f"def peerInputs : List PairScope.Request := [\n  {fixed_pair_scope.literals(plan.peer_requests)}]")
        claims = ["Batch.PairScope.VisitScope X", "Batch.Asset.MixedComplete X", "Batch.Asset.MixedCheckedStock X",
                  *(["Batch.Asset.MixedHistory X"] * 2), *(["Batch.Asset.MixedTripleHistory X"] * 3)]
        proofs = []
        facts = ["claim"]
        if version >= 2:
            history = info["history"] = plan.history.report()
            history["forecasts"] = {}
            for i, (key, name, tag) in enumerate((("client", "seed", 0x166a00e4), ("provider1", "approve", 0x095ea7b3))):
                if version < 4:
                    release.dump(folder / key / "abi.json", [dict(type="function", name=name)])
                abi = json.loads((folder / key / "abi.json").read_bytes())
                methods = {row["name"]: (tag + n, 2, False) for n, row in enumerate(abi)}
                proofs.append(f"def tags : List Nat := {[t for t, _, _ in methods.values()]}")
                workload = fixed_project.generation_options(plan, i, {})["workload"]
                history["forecasts"][key] = workload(methods)
            for i, replay in enumerate(plan.history.replays):
                definition, claim, theorem, _ = replay.render(
                    i, plan.rules.tokens, plan.indices, "_root_.ClientDSL.LiquidityMarket", "native_decide")
                lines.append(definition)
                claims.append(claim)
                proofs.append(theorem)
            lines.append("def observed1 : List PairScope.Request := ProjectReplay.requests trace0 1 ++ "
                         "ProjectReplay.requests trace1 1")
            claims.append("Batch.PairScope.Contains _root_.Provider1DSL.Token.methods rd1 wr1 peerInputs observed1")
            tags = "leaf1 matches0 matches1 matches2 observedScope1 scope1 supplied trace0Checked trace1Checked"
            if version >= 3:
                for _, definition, claim, checks in release.market_network(plan):
                    lines.append(definition)
                    claims.append(claim)
                    proofs.append(checks)
                tags = "clearImage1 " + tags.split(" trace")[0] + " supportedImages"
                for i in range(2):
                    tags += "".join(f" trace{i}{suffix}" for suffix in
                                    ("Checked", "Executed", "Ready", "Start0", "Start1", "Start2"))
            facts = [f"Hence.{ns}.{tag}._native.native_decide.ax_1_{n}"
                     for ns, tags in [
                         ("Client", "certified destinations entries entries entries selector0 wired"),
                         ("PairLink", tags),
                         ("Provider1", "destinations entries entries entries pairQueries wired")]
                     for n, tag in enumerate(tags.split())]
        release.dump(folder / "project.json", info)
        lines.extend(["def Delivery : Prop :=", *claims, "#eval IO.println", *proofs,
                      "theorem delivered : Delivery := PairLink.verified"])
        proof = "\n".join(lines).encode()
        if version >= 4:
            import fixed_pair_link
            head = fixed_pair_link.PROOF_HEAD
            proof = statement.replace(head, "\n" + "\n".join(proofs[:2]) + head, 1).encode()
        (folder / "Linked.lean").write_bytes(proof)
        audit = dict(theorem="Hence.Request.delivered", policy="native",
                     standard=["Classical.choice", "Quot.sound", "propext"], sourceProofSHA256=release.sha(proof),
                     additional=[dict(name=name, claim="claim", provider="native_decide") for name in facts])
        release.dump(folder / "Linked.lean.trust.json", audit)

        with patch.object(release.subprocess, "run") as run:
            record = release.build_market_project(self.root, folder, version)
            run.assert_called_once_with([release.sys.executable, "-B", "scripts/hence_alpha.py", "build",
                                         release.MARKET_PROJECT_SOURCES[version], folder, "--engine", "project",
                                         "--trust", "native"], cwd=self.root, check=True)
        self.assertEqual(record["format"], version)
        self.assertEqual(len(record["files"]), 11)
        self.assertEqual(record["inputs"], {name: verifier.digest(self.root / name) for name in inputs})
        self.assertEqual(record["facts"], {"native_decide": {1: 1, 2: 22, 3: 34, 4: 34}[version]})
        manifest = dict(compilerOnly=True, scope=scope + release.MARKET_PROJECT_SCOPES[version], marketProject=record)
        files = release.inventory(self.root)
        check = verifier.market_project_profile
        self.assertIn("LiquidityMarket", check(self.root, files, pinned, manifest))
        with self.assertRaisesRegex(ValueError, "Unexpected " + spec.stem):
            check(self.root, files, {}, manifest)
        with self.assertRaisesRegex(ValueError, "Unexpected " + spec.stem):
            check(self.root, files, pinned, dict(manifest, compilerOnly=False))
        with self.assertRaisesRegex(ValueError, spec.stem + " inventory"):
            check(self.root, {}, pinned, manifest)
        for change in (dict(scope=scope), dict(marketProject=None), dict(marketProject=record | {"facts": {}}),
                       dict(marketProject=record | {"format": 3 - version})):
            with self.assertRaisesRegex(ValueError, spec.stem):
                check(self.root, files, pinned, manifest | change)

        def reject(message):
            with self.assertRaisesRegex(ValueError, message):
                release.market_project_record(folder, self.root, version)

        if version == 1:
            scope_file = spec.parent / "LiquidityInterleave.scope.json"
            original = scope_file.read_bytes()
            release.dump(scope_file, list(reversed(json.loads(original))))
            reject("peer scope")
            scope_file.write_bytes(original)
        else:
            self.assertEqual(release.market_project_record(folder, self.root, version), record)
            history = record["project"]["history"]
            self.assertEqual([(r["transactions"], r["nested"], r["gasUsed"]) for r in history["replays"]],
                             [(63, 112, 3749019), (117, 313, 6306827)])
            self.assertEqual(record["obligations"]["Batch.ProjectReplay.firstDivergence"], 2)
            self.assertEqual(record["obligations"]["Batch.ProjectReplay.binds"], 2)
            self.assertEqual(record["obligations"]["Batch.PairScope.Contains"], 1)
            self.assertEqual(history["forecasts"]["provider1"]["expected_calls"], 43)
            for i, name in enumerate(path for path in inputs if path.endswith("history.jsonl")):
                path = self.root / name
                original = path.read_bytes()
                rows = original.splitlines(keepends=True)
                rows[0] = json.dumps(dict(json.loads(rows[0]), timestamp=987654321)).encode() + b"\n"
                path.write_bytes(b"".join(rows))
                reject(f"trace{i}")
                path.write_bytes(original)
            original = spec.read_bytes()
            spec.write_bytes(original.replace(b"MarketGuided", b"MarketShared", 1))
            reject("Unexpected MarketReplay inputs")
            spec.write_bytes(original.replace(b"holdout/history.jsonl", b"history.jsonl"))
            reject("Unexpected MarketReplay inputs")
            spec.write_bytes(original)
            for i, name in enumerate(path for path in inputs if path.endswith("gas.tsv")):
                gas = self.root / name
                original = gas.read_bytes()
                rows = original.splitlines(keepends=True)
                cells = rows[1].split(b"\t")
                column = rows[0].split(b"\t").index(b"MarketGuided")
                cells[column] = str(int(cells[column]) + 1).encode()
                rows[1] = b"\t".join(cells)
                gas.write_bytes(b"".join(rows))
                reject(f"trace{i}")
                gas.write_bytes(original)
            release.dump(folder / "Linked.lean.trust.json", audit | dict(
                additional=[r for r in audit["additional"] if "trace1Checked" not in r["name"]]))
            reject("native trust dependencies")
            release.dump(folder / "Linked.lean.trust.json", audit)
            mutations = [(b"trace1 = none", b"trace0 = none", "trace1"),
                                          (b"ProjectReplay.requests trace1", b"ProjectReplay.requests trace0", "scope"),
                                          (b"Batch.PairScope.Contains", b"Other", "history, stock or scope")]
            if version >= 3:
                mutations.extend([(b"ProjectSymbolic.Family ", b"Other ", "history, stock or scope"),
                                  (b"ProjectNetwork.Certified ", b"Other ", "history, stock or scope"),
                                  (b"ProjectNetwork.Replayed ", b"Other ", "history, stock or scope"),
                                  (b"peer2.addr", b"peer1.addr", "deployments"),
                                  (b"trace0Executed", b"trace1Executed", "network trace0")])
            if version >= 4:
                self.assertEqual(record["obligations"]["GeneralSettlement"], 1)
                self.assertEqual(record["obligations"]["GeneralSettlement.Batch.Asset.MixedTripleHistory"], 3)
                mutations.extend([(original, changed, "GeneralSettlement") for original, changed in [
                    (b"GeneralSettlement p0 rd0 wr0", b"True -- GeneralSettlement p0 rd0 wr0"),
                    (b"def GeneralSettlement ", b"def Weakened "),
                    (b"Asset.mixedProvider init1", b"Asset.mixedScopedProvider init1"),
                    (b"Asset.mixedCheckStock ", b"Asset.mixedScopedCheckStock "),
                    (b"Batch.Asset.MixedTripleHistory ", b"Batch.Asset.MixedHistory "),
                    (b"Asset.Exchange 997 1000", b"Asset.Exchange 998 1000"),
                    (b"MixedCheckedStock (mixedProvider1General", b"MixedCheckedStock (mixedProvider1")]])
            for before, after, reason in mutations:
                changed = proof.replace(before, after, 1)
                (folder / "Linked.lean").write_bytes(changed)
                release.dump(folder / "Linked.lean.trust.json", audit | dict(sourceProofSHA256=release.sha(changed)))
                reject(reason)
            (folder / "Linked.lean").write_bytes(proof)
            release.dump(folder / "Linked.lean.trust.json", audit)
        release.dump(folder / "project.json", info | dict(roles={"shares": "client"}))
        reject("project metadata")
        release.dump(folder / "project.json", info)
        original = (folder / "provider1/runtime.hex").read_text()
        (folder / "provider1/runtime.hex").write_text("00")
        reject("provider1 runtime")
        (folder / "provider1/runtime.hex").write_text(original)
        changed = proof.replace(b"MixedCheckedStock", b"Other")
        (folder / "Linked.lean").write_bytes(changed)
        reject("proof digest")
        release.dump(folder / "Linked.lean.trust.json", audit | dict(sourceProofSHA256=release.sha(changed)))
        reject("history, stock or scope")

    def test_share_pool_controls_and_profile_gate(self):
        package = self.root / "artifacts/SharePool"
        with patch.object(release.subprocess, "run") as run, patch.object(release, "share_pool_record") as record:
            self.assertIs(release.build_share_pool(self.root, package, 1), record.return_value)
            self.assertEqual(run.call_args_list, [
                call([release.sys.executable, "-B", "scripts/hence_alpha.py", "build", "examples/fixed/SharePool.lean",
                      package, "--engine", "fixed", "--trust", "native", "--expected-calls", "100"],
                     cwd=self.root, check=True),
                call([release.sys.executable, "-B", "scripts/test_release_share_pool.py", package],
                     cwd=self.root, check=True)])
            record.assert_called_once_with(package, self.root)
        version = release.TRUSTED_FORMAT
        pinned = dict(TRUSTED_FORMAT=version, SHARE_POOL_FORMAT=1)
        profile = dict(compilerOnly=True, scope=release.COMPILER_SCOPES[version] + release.SHARE_POOL_SCOPE)
        self.assertEqual(verifier.share_pool_profile(self.root, {}, pinned, {}), "")
        self.assertEqual(verifier.share_pool_profile(self.root, {}, {"TRUSTED_FORMAT": version}, profile), "")
        with self.assertRaisesRegex(ValueError, "SharePool compiler coverage"):
            verifier.share_pool_profile(self.root, {}, pinned, profile)
        files = self.seal_trusted({"format": version, "composition": {}})
        with self.assertRaisesRegex(ValueError, "SharePool compiler coverage"):
            verifier.trusted_profile(self.root, files, pinned)

    def test_legacy_share_pool_rebuild_uses_pinned_generators(self):
        source = self.root / "legacy"
        scripts = source / "scripts"
        scripts.mkdir(parents=True)
        driver = scripts / "release.py"
        driver.write_text("""
from pathlib import Path
def build_artifacts(root, revision, *, linked, trusted, compiler_only):
    import fixed_pair_certificate, share_pool_bundle
    assert trusted and compiler_only and not linked
    assert root == Path(__file__).resolve().parents[1]
    (root / "checked").write_text(revision + fixed_pair_certificate.mode + share_pool_bundle.mode)
""")
        for version in (1, 2):
            for module in ("fixed_pair_certificate", "share_pool_bundle"):
                (scripts / f"{module}.py").write_text(f"mode = 'v{version}'")
            pinned = dict(runpy.run_path(str(driver)), SHARE_POOL_FORMAT=version)
            with patch.dict(release.sys.modules, fixed_pair_certificate=Mock(mode="v3"), share_pool_bundle=Mock(mode="v3")):
                verifier.rebuild_trusted(source, self.revision, pinned, linked=False, compiler_only=True)
            self.assertEqual((source / "checked").read_text(), self.revision + f"v{version}v{version}")

    def test_share_pool_linked_controls(self):
        bundle = self.root / "artifacts/SharePool"
        linked = Mock()
        with patch.dict(release.sys.modules, share_pool_bundle=linked), patch.object(release.subprocess, "run") as run:
            self.assertIs(release.build_share_pool(self.root, bundle), linked.record.return_value)
            self.assertEqual(run.call_args_list, [
                call([release.sys.executable, "-B", "scripts/hence_alpha.py", "certify", "examples/fixed/SharePool.lean",
                      bundle, "--engine", "fixed", "--trust", "native", "--optimize", "--rules", "examples/fixed/SharePool.rules",
                      "--pair-scope", "bench/results/share_pool_compilers/strict/requests.json",
                      "--expected-calls", "100"], cwd=self.root, check=True),
                call([release.sys.executable, "-B", "scripts/test_release_share_pool.py", bundle, "--linked"],
                     cwd=self.root, check=True)])
            linked.record.assert_called_once_with(bundle, self.root, version=3)

    def test_share_pool_extension_selected_by_revision(self):
        version = release.TRUSTED_FORMAT
        pinned = dict(TRUSTED_FORMAT=version)
        base = dict(compilerOnly=True, scope=release.COMPILER_SCOPES[version])
        for extension in (0, 1, 2, 3):
            self.assertEqual(release.share_pool_format(dict(pinned, SHARE_POOL_FORMAT=extension)), extension)
        for invalid in (-1, True, 3.0, 4, "1"):
            with self.assertRaisesRegex(ValueError, "Unsupported SharePool"):
                verifier.share_pool_profile(self.root, {}, dict(pinned, SHARE_POOL_FORMAT=invalid), base)
        for extension, suffix, history, profile in (
                (1, release.SHARE_POOL_SCOPE, "PairHistory.Total", "abi-only"),
                (2, release.SHARE_POOL_LINKED_SCOPE, "PairHistory.DialogueSeries", "certified-tokens"),
                (3, release.SHARE_POOL_CALLBACK_SCOPE, "PairHistory.DialogueSeries", "certified-tokens")):
            linked = Mock()
            selected = dict(pinned, SHARE_POOL_FORMAT=extension)
            name = "runtime.hex" if extension == 1 else "package/runtime.hex"
            files = {"artifacts/SharePool/" + name: "digest"}
            record = dict(format=extension, history=history, profile=profile, files={name: "digest"},
                          requires=["LP.Separate", "PairHistory.Covers", "Coverage.SupportedSeries"]
                          if extension == 1 else ["Remote.pins"], assumptions=["direct calls"], facts={"native_decide": 7})
            if extension == 3:
                record.update(callbacks="PairHistory.RoleCallbacks", client={"callbacks": "PairHistory.Callbacks"})
            manifest = dict(base, scope=base["scope"] + suffix, sharePool=record)
            with self.subTest(extension=extension), patch.dict(release.sys.modules, share_pool_bundle=linked), \
                    patch.object(release, "share_pool_record") as client:
                validator = client if extension == 1 else linked.record
                validator.return_value = record
                self.assertIn("SharePool", verifier.share_pool_profile(self.root, files, selected, manifest))
                options = {} if extension == 1 else {"version": extension}
                validator.assert_called_once_with(self.root / "artifacts/SharePool", self.root, **options)
                if extension == 3:
                    for change in (dict(callbacks="PairHistory.Callbacks"), dict(client={}), dict(client=None)):
                        with self.assertRaisesRegex(ValueError, "SharePool callback"):
                            verifier.share_pool_profile(self.root, files, selected, dict(manifest, sharePool=record | change))
                for other in {0, 1, 2, 3} - {extension}:
                    with self.assertRaises(ValueError):
                        verifier.share_pool_profile(self.root, files, dict(pinned, SHARE_POOL_FORMAT=other), manifest)
                with self.assertRaisesRegex(ValueError, "SharePool inventory"):
                    verifier.share_pool_profile(self.root, {}, selected, manifest)
                with self.assertRaisesRegex(ValueError, "SharePool compiler coverage"):
                    verifier.share_pool_profile(self.root, files, selected, dict(manifest, scope=base["scope"]))
                for change in (dict(format=True), dict(history="unknown"), dict(profile="unknown"),
                               dict(requires=[]), dict(assumptions=[]), dict(facts={}), dict(extra=True)):
                    with self.subTest(change=change), self.assertRaisesRegex(ValueError, "SharePool"):
                        verifier.share_pool_profile(self.root, files, selected, dict(manifest, sharePool=record | change))

    def test_pool_certification_and_mutation_checks(self):
        root = self.root / "artifacts/Trusted"
        for name in ("LiquidityMarket", "PoolShares"):
            with self.subTest(name=name), patch.object(trust_suite.subprocess, "run") as run, \
                    patch("liquidity_bundle.record") as record:
                self.assertIs(trust_suite.liquidity_market(root, name), record.return_value)
                self.assertEqual(run.call_args_list, [
                    call([release.sys.executable, "-B", "scripts/hence_alpha.py", "certify",
                          f"examples/fixed/{name}.lean", root / name, "--engine", "fixed", "--trust", "native",
                          "--rules", f"examples/fixed/{name}.rules", "--expected-calls", "100"],
                         cwd=trust_suite.ROOT, check=True),
                    call([release.sys.executable, "-B", "scripts/test_liquidity_bundle.py", root / name],
                         cwd=trust_suite.ROOT, check=True)])
                record.assert_called_once_with(root, trust_suite.ROOT, name)

    def test_compiler_only_runs_short_controls_from_pinned_source(self):
        source = self.root / "current"
        (source / "scripts").mkdir(parents=True)
        (source / "lean-toolchain").write_text("toolchain")
        (source / "scripts/compiler_regressions.py").touch()
        # Failed controls must prevent certification, including on --revision.
        with patch.object(release.subprocess, "run", side_effect=RuntimeError("failed")) as run:
            with self.assertRaisesRegex(RuntimeError, "failed"):
                release.build_artifacts(source, self.revision, trusted=True, compiler_only=True)
        run.assert_called_once_with([release.sys.executable, "-B", "scripts/compiler_regressions.py"],
                                    cwd=source, check=True)
        self.assertFalse((source / "artifacts").exists())

    def seal_trusted(self, profile):
        trusted = self.root / "artifacts/Trusted"
        trusted.mkdir(exist_ok=True)
        release.dump(trusted / "manifest.json", profile)
        checks = {"checks": "Trusted/manifest.json", "sha256": verifier.digest(trusted / "manifest.json")}
        if "format" in profile:
            checks["format"] = profile["format"]
        release.dump(self.root / "artifacts/manifest.json",
                     dict(commit=self.revision, compilerOnly=True, trusted=checks))
        self.rehash()
        return verifier.snapshot(self.root)

    def peer_case(self):
        case = {"conditions": {"assumptions": ["installed peer"], "runtimeCodeCheck": False}, "files": {}}
        for name in ("Matching.hence", "Quotes.hence", "approved/AutoProof.lean", "linked/Certificate.lean"):
            self.peer_file(case, name, "")
        for folder in ("approved", "linked"):
            for name in ("runtime.hex", "creation.hex", "trust.json", "abi.json"):
                self.peer_file(case, folder + "/" + name, "00")
        self.peer_file(case, "linked/assumptions.json", json.dumps(case["conditions"]))
        return case

    def peer_file(self, case, name, data):
        path = "CertifiedPeer/" + name
        self.write("artifacts/Trusted/" + path, data)
        case["files"][path] = verifier.digest(self.root / "artifacts/Trusted" / path)

    def fixed_receipt(self, label):
        data = {}
        for name in ("Certificate.lean", "Expected.lean", "Request.lean", "abi.json",
                     "runtime.hex", "creation.hex", "trust.json"):
            self.write(f"artifacts/Trusted/{label}/{name}", "00")
            data[name] = release.sha(b"00")
        return dict(files=data, policy=label.split("-")[1], theorem="Hence.Request.delivered")

    def test_peer_version_and_rehashed_tampering(self):
        pinned = {"TRUSTED_FORMAT": 2}
        profile = {"composition": {}}

        def seal():
            return self.seal_trusted(profile)

        legacy = seal()
        self.assertIn("v1", verifier.trusted_profile(self.root, legacy, {}))
        with self.assertRaisesRegex(ValueError, "trusted v2"):
            verifier.trusted_profile(self.root, legacy, pinned)
        profile["format"] = 2
        with self.assertRaisesRegex(ValueError, "certified peer file inventory"):
            verifier.trusted_profile(self.root, seal(), pinned)
        case = self.peer_case()
        profile["composition"]["CertifiedPeer"] = case
        fresh = seal()
        self.assertIn("v2", verifier.trusted_profile(self.root, fresh, pinned))
        with self.assertRaisesRegex(ValueError, "v1"):
            verifier.trusted_profile(self.root, fresh, {})

        self.peer_file(case, "linked/assumptions.json", json.dumps(dict(case["conditions"], runtimeCodeCheck=True)))
        with self.assertRaisesRegex(ValueError, "changed certified peer assumptions"):
            verifier.trusted_profile(self.root, seal(), pinned)

        # A self-consistent rewrite of every digest still differs from replay.
        case["conditions"]["runtimeCodeCheck"] = True
        self.peer_file(case, "linked/trust.json", '{"additional":[]}')
        forged = seal()
        verifier.trusted_profile(self.root, forged, pinned)
        with self.assertRaisesRegex(ValueError, "Rebuilt release: changed"):
            verifier.compare("Rebuilt release", forged, fresh)

        v3 = {"TRUSTED_FORMAT": 3}
        with self.assertRaisesRegex(ValueError, "trusted v3"):
            verifier.trusted_profile(self.root, forged, v3)
        profile["format"] = 3
        with self.assertRaisesRegex(ValueError, "Missing Fixed"):
            verifier.trusted_profile(self.root, seal(), v3)
        profile["fixed"] = {k: self.fixed_receipt(k) for k in release.FIXED_V3}
        self.assertIn("v3", verifier.trusted_profile(self.root, seal(), v3))
        (self.root / "artifacts/Trusted/Bounds-z3/Request.lean").unlink()
        with self.assertRaisesRegex(ValueError, "Invalid Fixed"):
            verifier.trusted_profile(self.root, seal(), v3)

    def fixed_link_proof(self, trusted):
        proof = trusted / "FixedLink/FixedLink.lean"
        proof.parent.mkdir()
        proof.write_text("linked proof")
        report = proof.with_suffix(".lean.trust.json")
        audit = dict(policy="native", theorem="Hence.Request.delivered",
                     sourceProofSHA256=verifier.digest(proof),
                     additional=[dict(name=f"Hence.{scope}._native.native_decide.ax_1_1",
                                      provider="native_decide")
                                 for scope in ("Client.certified", "Provider.certified",
                                               "FixedLink.serves", "FixedLink.values")])
        release.dump(report, audit)
        return proof, report, audit

    def test_fixed_link_version_and_rehashed_tampering(self):
        trusted = self.root / "artifacts/Trusted"
        fixed = {k: self.fixed_receipt(k) for k in release.FIXED_V3}
        cases = {"CertifiedPeer": self.peer_case()}
        profile = dict(format=3, composition=cases, fixed=fixed)

        def verify():
            files = self.seal_trusted(profile)
            return verifier.trusted_profile(self.root, files, {"TRUSTED_FORMAT": 4})

        with self.assertRaisesRegex(ValueError, "trusted v4"):
            verify()
        profile["format"] = 4
        with self.assertRaisesRegex(ValueError, "Missing Fixed"):
            verify()

        def compile_fixed(action, source, bundle, policy):
            if action == "verify":
                return
            self.assertEqual(bundle.name, source.stem + "-" + policy)
            receipt = self.fixed_receipt(bundle.name)
            facts = [dict(name="Fact.native", provider="native_decide")]
            if policy != "native":
                facts.extend(dict(name=f"Fact.{stage}.solver", provider=policy, query="(assert (not (<= (* x y) k)))")
                             for stage in ("deployed", "preserved"))
            release.dump(bundle / "trust.json", dict(policy=policy, theorem=receipt["theorem"], additional=facts))

        with patch("fixed_views.workers", return_value=1), patch("fixed_views.run", side_effect=compile_fixed) as run:
            fixed = profile["fixed"] = dict(trust_suite.fixed_packages(trusted))
        self.assertEqual({c.args[1].stem for c in run.call_args_list if c.args[0] == "verify"}, {"Bounds", "Settings"})
        self.assertEqual(set(fixed), release.FIXED_BY_VERSION[release.TRUSTED_FORMAT])
        fixed.pop("DistinctMarket-native")
        fixed.pop("Portfolio-native")
        fixed.pop("Collection-native")  # v4 predates the token link
        with self.assertRaisesRegex(ValueError, "Invalid Fixed inventory for CountCache"):
            verify()
        assumptions = dict(profile="abi-only", requires="Coverage.SupportedSeries",
                           totality="Timed.TotalWithPeers", staticcalls=[dict(method="count")])
        client = trusted / "CountCache-native"
        peer = trusted / "Count-native"
        release.dump(client / "assumptions.json", assumptions)
        fixed[client.name]["files"]["assumptions.json"] = verifier.digest(client / "assumptions.json")
        with self.assertRaisesRegex(ValueError, "Invalid Fixed link inventory"):
            verify()
        proof, report, audit = self.fixed_link_proof(trusted)
        with patch.object(trust_suite.subprocess, "run") as run:
            link = cases["FixedLink"] = trust_suite.fixed_link(trusted)
        run.assert_called_once_with([release.sys.executable, "-B", "scripts/hence_alpha.py", "link",
                                     "examples/fixed/CountCache.lean", client,
                                     "examples/fixed/Count.lean", peer, "--trust", "native", "--out", proof],
                                    cwd=release.ROOT, check=True)
        self.assertIn("v4", verify())
        self.assertEqual(link["facts"], {"native_decide": 4})
        self.assertEqual(link["clientAssumptions"], assumptions)
        self.assertEqual(link["peerRuntimeSha256"], release.sha(bytes([0])))

        # Re-seal every modified file and both manifests before each check.
        for path, inventory, replacement, expected in (
                (report, link, None, "Invalid Fixed link inventory"),
                (report, link, json.dumps(dict(audit, additional=audit["additional"][1:])), "proof namespace"),
                (report, link, json.dumps(dict(audit, additional=audit["additional"][:-1])), "getter value fact"),
                (proof, link, "different proof", "trust report does not cover"),
                (peer / "runtime.hex", fixed[peer.name], "01", "Mismatched Fixed link"),
                (client / "assumptions.json", fixed[client.name],
                 json.dumps(dict(assumptions, staticcalls=[dict(method="changed")])), "Mismatched Fixed link")):
            with self.subTest(file=path.name, expected=expected):
                original = path.read_bytes()
                key = path.relative_to(trusted).as_posix() if inventory is link else path.name
                if replacement is None:
                    path.unlink()
                    del inventory["files"][key]
                else:
                    path.write_text(replacement)
                    inventory["files"][key] = verifier.digest(path)
                with self.assertRaisesRegex(ValueError, expected):
                    verify()
                path.write_bytes(original)
                inventory["files"][key] = verifier.digest(path)
        self.assertIn("v4", verify())

    def fixed_v5(self):
        trusted = self.root / "artifacts/Trusted"
        fixed = {k: self.fixed_receipt(k) for k in release.FIXED_V4}
        client = trusted / "CountCache-native"
        receipt = fixed[client.name]
        audit = dict(policy="native", theorem=receipt["theorem"], additional=[
            dict(name="Hence.FixedRequest.certified._native.native_decide.ax_1_1", provider="native_decide")])
        abi = dict(profile="abi-only", requires="Coverage.SupportedSeries",
                   totality="Timed.TotalWithPeers", staticcalls=[dict(method="count", args=[])])
        for name, record in (("trust.json", audit), ("assumptions.json", abi)):
            release.dump(client / name, record)
            receipt["files"][name] = verifier.digest(client / name)
        self.fixed_link_proof(trusted)
        cases = dict(CertifiedPeer=self.peer_case(), FixedLink=release.fixed_link_record(trusted))
        profile = dict(format=4, composition=cases, fixed=fixed)

        def verify():
            files = self.seal_trusted(profile)
            return verifier.trusted_profile(self.root, files, {"TRUSTED_FORMAT": 5})

        with self.assertRaisesRegex(ValueError, "trusted v5"):
            verify()
        profile["format"] = 5
        with self.assertRaisesRegex(ValueError, "Invalid conditional Fixed inventory"):
            verify()
        proof = trusted / "FixedAssumed/FixedAssumed.lean"
        proof.parent.mkdir()
        proof.write_text("conditional history")
        metadata = proof.with_suffix(".lean.assumptions.json")
        law = dict(signature="count()", target="any", arguments="any", reply="successful uint256", maximum=100)
        conditions = dict(theorem=receipt["theorem"], sourceProofSHA256=verifier.digest(proof),
                          expression="saved", maximum=100, scope="supported-direct-histories", assumptions=[law])
        release.dump(metadata, conditions)
        report = proof.with_suffix(".lean.trust.json")
        facts = dict(audit, sourceProofSHA256=verifier.digest(proof))
        release.dump(report, facts)
        with patch.object(trust_suite.subprocess, "run") as run:
            bound = cases["FixedAssumed"] = trust_suite.fixed_assumed(trusted)
        run.assert_called_once_with([release.sys.executable, "-B", "scripts/hence_alpha.py", "prove",
                                     "examples/fixed/CountCache.lean", "--engine", "fixed",
                                     "--bound", "saved <= 100", "--assume", "count() <= 100",
                                     "--package", client, "--trust", "native", "--out", proof],
                                    cwd=release.ROOT, check=True)
        self.assertIn("v5", verify())
        self.assertEqual(bound["conditions"], conditions)
        self.assertEqual(bound["clientAssumptions"], abi)
        for name in ("runtime.hex", "creation.hex", "abi.json", "trust.json", "assumptions.json"):
            self.assertEqual(bound["inputs"][name], receipt["files"][name])

        return profile

    def test_fixed_assumed_bound_and_rehashed_tampering(self):
        profile = self.fixed_v5()
        trusted = self.root / "artifacts/Trusted"
        cases = profile["composition"]
        bound = cases["FixedAssumed"]
        client = trusted / bound["client"]
        receipt = profile["fixed"][client.name]
        proof = trusted / bound["proof"]
        report = trusted / bound["report"]
        metadata = trusted / bound["sidecar"]
        facts = json.loads(report.read_bytes())
        conditions = bound["conditions"]
        law, = conditions["assumptions"]

        def verify():
            return verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": 5})

        # Even a new digest for every file, sidecar and manifest cannot choose the law.
        changes = [dict(scope="dsl"), dict(maximum=101), dict(maximum=100.0), dict(expression="counter"),
                   dict(assumptions=[]), dict(assumptions=[law, law]), dict(sourceProofSHA256="0" * 64)]
        for key, val in (("target", "Count"), ("arguments", "none"), ("reply", "all"),
                         ("maximum", 101), ("signature", "count(address)")):
            changes.append(dict(assumptions=[dict(law, **{key: val})]))
        for change in changes:
            with self.subTest(change=change):
                rewritten = bound["conditions"] = dict(conditions, **change)
                release.dump(metadata, rewritten)
                bound["files"][bound["sidecar"]] = verifier.digest(metadata)
                with self.assertRaisesRegex(ValueError, "Unexpected conditional Fixed bound"):
                    verify()
        bound["conditions"] = conditions
        release.dump(metadata, conditions)
        bound["files"][bound["sidecar"]] = verifier.digest(metadata)
        for change in (dict(sourceProofSHA256="0" * 64), dict(policy="z3"), dict(additional=[])):
            with self.subTest(change=change):
                release.dump(report, dict(facts, **change))
                bound["files"][bound["report"]] = verifier.digest(report)
                with self.assertRaisesRegex(ValueError, "Conditional Fixed trust report"):
                    verify()
        release.dump(report, facts)
        bound["files"][bound["report"]] = verifier.digest(report)
        (client / "creation.hex").write_text("01")
        receipt["files"]["creation.hex"] = verifier.digest(client / "creation.hex")
        with self.assertRaisesRegex(ValueError, "Mismatched conditional Fixed"):
            verify()
        (client / "creation.hex").write_text("00")
        receipt["files"]["creation.hex"] = verifier.digest(client / "creation.hex")
        self.assertIn("v5", verify())

        # A rewrite of all three files can make the hashes agree locally.
        # Rebuilding from the pinned revision must still catch such a change.
        original = self.seal_trusted(profile)
        proof.write_text("weakened history")
        conditions["sourceProofSHA256"] = facts["sourceProofSHA256"] = verifier.digest(proof)
        release.dump(metadata, conditions)
        release.dump(report, facts)
        cases["FixedAssumed"] = release.fixed_assumed_record(trusted)
        self.assertIn("v5", verify())
        with self.assertRaisesRegex(ValueError, "Rebuilt release: changed"):
            verifier.compare("Rebuilt release", self.seal_trusted(profile), original)
        metadata.unlink()
        del cases["FixedAssumed"]["files"][bound["sidecar"]]
        with self.assertRaisesRegex(ValueError, "Invalid conditional Fixed inventory"):
            verify()

    def collection_client(self, profile):
        trusted = self.root / "artifacts/Trusted"
        client = trusted / "Collection-native"
        receipt = profile["fixed"][client.name] = self.fixed_receipt(client.name)
        receipt["source"] = "examples/fixed/Collection.lean"
        self.write(receipt["source"], "collection source")
        self.write("backend/token.creation.hex", "0x6001\n")
        self.write("backend/token.runtime.hex", "02\n")
        calls = dict(profile="abi-only", requires="Coverage.SupportedSeries",
                     totality="Timed.TotalWithPeers", acknowledgement="true-only",
                     staticcalls=[dict(name="balance", method="balanceOf", target=0, tag=1889567281,
                                       args=["self"], output=None)],
                     calls=[dict(name="collect", signature="transferFrom(address,address,uint256)", target=0, tag=599290589, types=["uint256"],
                                 args=["sender", "self", "arg0"], writes=[[1, "arg0"]])])

        def fact(name):
            return dict(name=f"Hence.{name}._native.native_decide.ax_1_1",
                        provider="native_decide", claim="decide ... = true")

        receipt["facts"] = {"native_decide": 1}
        audit = dict(theorem=receipt["theorem"], policy="native", additional=[fact("FixedRequest.certified")],
                     standard=["Classical.choice", "Quot.sound", "propext"])
        for name, record in (("assumptions.json", calls), ("trust.json", audit)):
            release.dump(client / name, record)
            receipt["files"][name] = verifier.digest(client / name)
        return client, receipt, calls, audit

    def collection_proof(self, audit, text):
        trusted = self.root / "artifacts/Trusted"
        proof = trusted / "TokenLink/TokenLink.lean"
        proof.parent.mkdir()
        proof.write_text("def boot : Bytes := [0]\ndef code : Bytes := [0]\n" + text)
        report = proof.with_suffix(".lean.trust.json")
        facts = [dict(audit["additional"][0], name=f"Hence.{name}._native.native_decide.ax_1_1")
                 for name in ("Client.certified", "TokenLink.effects", "TokenLink.serves")]
        joint = dict(audit, sourceProofSHA256=verifier.digest(proof), additional=facts)
        release.dump(report, joint)
        return proof, report, facts, joint

    def test_token_link_and_rehashed_tampering(self):
        trusted = self.root / "artifacts/Trusted"
        profile = self.fixed_v5()
        cases = profile["composition"]

        def pinned_record(root, source):
            return release.fixed_token_record(root, source, 6)

        def verify():
            files = self.seal_trusted(profile)
            return verifier.trusted_profile(self.root, files, {"TRUSTED_FORMAT": 6, "fixed_token_record": pinned_record})

        with self.assertRaisesRegex(ValueError, "trusted v6"):
            verify()
        profile["format"] = 6
        with self.assertRaisesRegex(ValueError, "Missing Fixed"):
            verify()
        client, receipt, calls, audit = self.collection_client(profile)
        with self.assertRaisesRegex(ValueError, "token link inventory"):
            verify()
        proof, report, facts, joint = self.collection_proof(
            audit, "def initToken : Bytes := [96, 1]\ndef peer : Bytes := [2]\n")
        link = cases["TokenLink"] = pinned_record(trusted, self.root)
        self.assertIn("v6", verify())
        for version in (7, 8, 9, 10):
            with patch.dict(profile, format=version), self.assertRaisesRegex(ValueError, "Product certificate inventory"):
                verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": version})
        self.assertIn("v6", verify())
        self.assertEqual(link["facts"], {"native_decide": 3})
        with patch.dict(receipt, facts={"native_decide": 0}), self.assertRaisesRegex(ValueError, "Mismatched certified token"):
            verify()
        self.assertEqual(link["peerCreationSha256"], release.sha(bytes.fromhex("6001")))
        self.assertEqual(link["peerRuntimeSha256"], release.sha(bytes([2])))
        self.assertEqual(link["clientAssumptions"], calls)
        self.assertEqual(link["inputs"]["trust.json"], receipt["files"]["trust.json"])
        with self.assertRaisesRegex(ValueError, "trusted v5"):
            verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": 5})

        # Even rehashing both inventories and both manifests must not change
        # which requests, images and dependencies the link is about.
        for path, replacement, error in (
                (proof, b"changed proof", "proof digest"),
                (client / "runtime.hex", b"03", "bytecode differs"),
                (client / "creation.hex", b"03", "bytecode differs"),
                (self.root / "backend/token.runtime.hex", b"03", "bytecode differs"),
                (self.root / "backend/token.creation.hex", b"03", "bytecode differs"),
                (client / "assumptions.json", dict(calls, acknowledgement="anything"), "Collection requests"),
                (client / "assumptions.json", dict(calls, calls=[{k: v for k, v in calls["calls"][0].items()
                                                                 if k != "signature"}]), "Collection requests"),
                (client / "trust.json", dict(audit, additional=[]), "dependencies"),
                (report, dict(joint, policy="z3"), "trust report"),
                (report, dict(joint, standard=["unknown"]), "trust report"),
                (report, dict(joint, additional=facts[1:]), "service facts"),
                (report, dict(joint, additional=facts[:1]+facts[2:]), "service facts"),
                (report, dict(joint, additional=facts[:-1]), "service facts")):
            with self.subTest(file=path.name, change=replacement):
                before = path.read_bytes()
                if path.parent == client:
                    table, key = receipt["files"], path.name
                elif path.parent == proof.parent:
                    table, key = link["files"], path.relative_to(trusted).as_posix()
                else:
                    table, key = link["sources"], path.relative_to(self.root).as_posix()
                if isinstance(replacement, bytes):
                    path.write_bytes(replacement)
                else:
                    release.dump(path, replacement)
                table[key] = verifier.digest(path)
                with self.assertRaisesRegex(ValueError, error):
                    verify()
                path.write_bytes(before)
                table[key] = verifier.digest(path)
        for change in (dict(assumptions=[]), dict(peerRuntimeSha256="0"*64), dict(facts={"native_decide": 1})):
            cases["TokenLink"] = dict(link, **change)
            with self.assertRaisesRegex(ValueError, "Mismatched certified token"):
                verify()
        cases["TokenLink"] = link
        self.assertIn("v6", verify())
        # A replacement of the entire theorem and every digest must still
        # differ from the independently regenerated pinned source and proof.
        original = self.seal_trusted(profile)
        proof.write_text(proof.read_text() + "-- weakened theorem\n")
        release.dump(report, dict(joint, sourceProofSHA256=verifier.digest(proof)))
        cases["TokenLink"] = pinned_record(trusted, self.root)
        self.assertIn("v6", verify())
        with self.assertRaisesRegex(ValueError, "Rebuilt release: changed"):
            verifier.compare("Rebuilt release", self.seal_trusted(profile), original)

    @staticmethod
    def token_declaration(delivery, client, scope):
        # A fixed statement fixture independent of the generator and its checker.
        return f"""
def initToken : Bytes := [96, 1]
def peer : Bytes := [2]
def {delivery} : Prop :=
  ∃ p inv router groups,
    Timed.Certified [0] [0] p {client}.init {scope}.slots inv router
      {scope}.events {client}.methods groups (Views.ready {scope}.slots inv) ∧
    (∀ a, inv a → {scope}.condition a) ∧
    FixedPeers targets {client}.methods ∧ Interfaces requests {client}.methods ∧
    TokenPeer.Installed initToken peer ∧ Token.Implements peer ∧
    TokenPeer.Effects requests peer ∧ Remote.Local.Serves requests peer ∧
    Timed.BoundTokenEffects [0] router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
    Timed.BoundTokenValues [0] router {client}.methods groups {scope}.slots
      (Views.ready {scope}.slots inv) requests targets ∧
    Timed.TotalWithCatalog [0] [0] p {client}.init {scope}.slots inv router
      {client}.methods groups (Views.ready {scope}.slots inv) targets [peer]
#eval IO.println ("ABI " ++ {scope}.abi.json.compress)
theorem delivered : {delivery} := TokenLink.verified
"""

    def product_fixture(self, trusted, audit):
        self.write(release.PRODUCT_SOURCE, "product source")
        self.write(release.PRODUCT_RULES, (release.ROOT / release.PRODUCT_RULES).read_text())
        folder = trusted / "Product"
        package = folder / "package"
        package.mkdir(parents=True)
        for name in ("creation.hex", "runtime.hex", "abi.json", "Expected.lean", "Request.lean", "Certificate.lean"):
            (package / name).write_text("00" if name.endswith(".hex") else name)
        release.dump(package / "assumptions.json", dict(
            profile="abi-only", requires="Coverage.SupportedSeries", totality="Timed.TotalWithPeers",
            acknowledgement="true-only", calls=[dict(name=m) for m in ("supply", "sellX", "sellY")]))
        audit = dict(audit, policy="z3")
        release.dump(package / "trust.json", audit)

        def proof(name, text, extra=()):
            path = folder / (name + ".lean")
            path.write_text("Expected.lean\nCertificate.lean\n" + text)
            release.dump(path.with_suffix(".lean.trust.json"), dict(
                audit, sourceProofSHA256=verifier.digest(path), additional=[*audit["additional"], *extra]))

        solver = [dict(name="Hence.FixedModel.check", provider="z3", result="unsat",
                       query="q", sha256=release.sha(b"q"))]
        proof("Property", 'fixed_measure _root_.Product.State from "x*y"\n'
              'measure .nondecreasing\nTimed.ExactPeerProperty ...', solver)
        for i, (method, expr) in enumerate(release.PRODUCT_BOUNDS, 1):
            proof(f"Post{i}", f'def relation := fixed_call_post _root_.Product.State using '
                  f'_root_.Product.methods "{method}" from "{expr}"\n'
                  f'Timed.Postcondition Product.methods "{method}" relation', solver)
        proof("TokenLink", self.token_declaration("TokenDelivery", "_root_.Product", "FixedRequest"),
              [dict(name="Hence.TokenLink." + n, provider="native_decide") for n in ("effects", "serves")])
        for i, (method, expr) in enumerate(release.PRODUCT_SENDS, 1):
            proof(f"Sends{i}", f'def relation := fixed_sends _root_.Product.State using '
                  f'_root_.Product.methods "{method}" from "{expr}"\nTimed.Outgoing ...\n'
                  f'DSL.Fixed.Sends.Claim condition _root_.Product.methods "{method}" relation\n'
                  'def tokenInit : EVM.Bytes := [96, 1]\ndef tokenImage : EVM.Bytes := [2]\n'
                  'tokenInit = Token.init ∧ tokenImage = Token.code\n'
                  'IR.Auto.Batch.Timed.TokenOutgoing [0] router _root_.Product.methods '
                  f'groups slots ready "{method}" relation sendInterfaces\n')

    def fixed_v14(self):
        import fixed_funding
        trusted = self.root / "artifacts/Trusted"
        profile = self.fixed_v5()
        profile["format"] = 14
        cases = profile["composition"]
        _, _, _, audit = self.collection_client(profile)
        self.collection_proof(audit, self.token_declaration(
            "Delivery", "_root_.ClientDSL.Collection", "Client"))
        self.product_fixture(trusted, audit)
        for label, ns, scope, table in [
                ("TokenLink", "_root_.ClientDSL.Collection", "Client",
                 [(["balance()"], [7237]), (["collect(uint256)"], [61863])]),
                ("Product", "_root_.Product", "FixedRequest",
                 [([], []), (["supply(uint256,uint256)", "sellX(uint256,uint256)",
                              "sellY(uint256,uint256)"], [123, 234, 345])])]:
            src = trusted / label / "TokenLink.lean"
            report = src.with_suffix(".lean.trust.json")
            defs, claim, _, _ = fixed_funding.statements(ns, scope, table, "native_decide")
            payload = src.read_text().replace("def peer : Bytes := [2]\n", "def peer : Bytes := [2]\n" + defs)
            payload = payload.replace("    Timed.TotalWithCatalog ",
                                      claim.format(code=[0]) + "    Timed.TotalWithCatalog ")
            src.write_text(payload)
            data = json.loads(report.read_text())
            data["additional"].extend(dict(name=f"Hence.TokenLink.verified._native.native_decide.ax_1_{i}",
                                           provider="native_decide", claim="decide ... = true") for i in range(4))
            release.dump(report, dict(data, sourceProofSHA256=verifier.digest(src)))
        with patch.object(trust_suite, "ROOT", self.root), patch.object(trust_suite.subprocess, "run") as run:
            cases["TokenLink"] = trust_suite.fixed_token(trusted)
            cases["Product"] = trust_suite.product(trusted)
            for call in run.call_args_list:
                self.assertIn("--funded", call.args[0])

        return profile

    @staticmethod
    def role_report(names):
        rows = [dict(name=f"Hence.{name}._native.native_decide.ax_1_{i}",
                     provider="native_decide", claim="decide ... = true")
                for i, name in enumerate(names, 1)]
        return dict(theorem="Hence.Request.delivered", policy="native", additional=rows,
                    standard=["Classical.choice", "Quot.sound", "propext"])

    def fixed_v15(self):
        profile = self.fixed_v14()
        profile["format"] = 15
        root = self.root / "artifacts/Trusted"
        label = "Portfolio-native"
        client = profile["fixed"][label] = self.fixed_receipt(label)
        client["source"] = "examples/fixed/Portfolio.lean"
        path = root / label / "assumptions.json"
        release.dump(path, dict(profile="abi-only", totality="Timed.TotalWithPeers",
                                requires="Coverage.SupportedSeries", acknowledgement="true-only",
                                calls=[dict(name="collect")], staticcalls=[dict(method="count")]))
        client["files"][path.name] = verifier.digest(path)
        proof = root / "FixedRoles/Portfolio.lean"
        proof.parent.mkdir()
        proof.write_text("Portfolio delivery")
        audit = self.role_report(["Client.certified", "Peer0.certified", "RoleLink.serves0",
                                  "RoleLink.serves1", "RoleLink.values0", "RoleLink.effects1"])
        release.dump(proof.with_suffix(".lean.trust.json"), dict(audit, sourceProofSHA256=verifier.digest(proof)))
        profile["composition"]["FixedRoles"] = release.fixed_roles_record(root, self.root)
        return profile

    def test_v17_requires_both_token_roles_dialogue_and_product_histories(self):
        self.check_market(17, "MeasuredMarket", ())

    def test_v18_requires_distinct_deployed_addresses_and_product_histories(self):
        self.check_market(18, "DistinctMarket", (("coinX", "coinY"),))

    def test_v19_proves_sender_separation_on_success(self):
        self.check_market(19, "DistinctMarket", (("coinX", "coinY"),))

    def test_v20_requires_frame_gas_for_both_measured_swaps(self):
        self.check_market(20, "DistinctMarket", (("coinX", "coinY"),))

    def check_pool_profiles(self, root, profile, verify):
        pools = {}
        cases = profile["composition"]
        for version, name in ((21, "LiquidityMarket"), (22, "PoolShares")):
            proof_file = root / name / "RoleLink.lean"
            proof_file.parent.mkdir()
            proof_file.write_text(name)
            files = {f"{name}/RoleLink.lean": verifier.digest(proof_file)}
            pools[name] = {"files": files, "liquidity": [1, 2]}
            if name == "PoolShares":
                pools[name]["seed"] = {"method": "seed"}
            with patch.dict(profile, format=version), patch.dict(cases, pools), \
                    patch("liquidity_bundle.record", side_effect=lambda root, src, key: pools[key]) as record:
                description = verify(version)
                self.assertIn(f"v{version}", description)
                self.assertEqual(record.call_args_list, [call(root, self.root, key) for key in pools])
                for key, pool in pools.items():
                    self.assertIn(key, description)
                    with patch.dict(cases), self.assertRaisesRegex(ValueError, f"missing {key}"):
                        del cases[key]
                        verify(version)
                    for change, message in [({"files": {}}, "inventory"), ({"liquidity": [True, 2]}, "claims"),
                                            ({"liquidity": [1]}, "claims")]:
                        with self.subTest(version=version, key=key, change=change), \
                                patch.dict(cases, {key: pool | change}), self.assertRaisesRegex(
                                    ValueError, f"{key} {message}"):
                            verify(version)
                if version == 22:
                    with patch.dict(cases, PoolShares=pools["LiquidityMarket"]), self.assertRaisesRegex(
                            ValueError, "PoolShares inventory"):
                        verify(version)
                    with patch.dict(cases, PoolShares=dict(pools["PoolShares"])), self.assertRaisesRegex(
                            ValueError, "PoolShares claims"):
                        del cases["PoolShares"]["seed"]
                        verify(version)

    def check_market(self, current, contract, distinct):
        import fixed_roles
        self.write("scripts/fixed_roles.py", Path(fixed_roles.__file__).read_text())
        profile = self.fixed_v15()
        root = self.root / "artifacts/Trusted"
        cases = profile["composition"]

        def verify(version=current):
            return verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": version})

        self.assertIn("v15", verify(15))  # no MeasuredMarket source or artifacts
        profile["format"] = current
        with self.assertRaisesRegex(ValueError, "Missing Fixed coverage"):
            verify()
        label = contract + "-native"
        package = root / label
        client = profile["fixed"][label] = self.fixed_receipt(label)
        client["source"] = f"examples/fixed/{contract}.lean"
        self.write(client["source"], contract)
        tags = ["certified", "destinations", "entries", "entries", "entries", "wired"]
        client["facts"] = {"native_decide": len(tags)}
        calls = []
        for i, name in enumerate(["sellX", "sellY"]):
            read = dict(signature="balanceOf(address)", tag=0x70a08231, args=["self"])
            calls.append(dict(read, name=name, target=i, reads=[0, 1, 3], following=[
                dict(read, target=1 - i),
                dict(signature="transferFrom(address,address,uint256)", target=i,
                     tag=0x23b872dd, args=["sender", "self", "arg0"]),
                dict(read, target=i),
                dict(signature="transfer(address,uint256)", target=1 - i, tag=0xa9059cbb, args=["sender", "temp8"])]))
        abi = dict(profile="abi-only", totality="Timed.TotalWithPeers", requires="Coverage.SupportedSeries",
                   acknowledgement="true-only", staticcalls=[], calls=calls)
        release.dump(package / "abi.json", [
            dict(type="function", name=name, stateMutability="nonpayable",
                 inputs=[{"type": "uint256"}, {"type": "uint256"}], outputs=[])
            for name in ("sellX", "sellY")])
        release.dump(package / "assumptions.json", abi)
        release.dump(package / "trust.json", self.role_report(["FixedRequest." + t for t in tags]))
        client["files"] = {p.name: verifier.digest(p) for p in package.iterdir()}
        with self.assertRaisesRegex(ValueError, f"Invalid {contract} inventory"):
            verify()

        # Let the real linker emit the public conjunction from tiny inputs.
        rules = (("sellX", "coinX", "coinY", "997", "1000"),
                 ("sellY", "coinY", "coinX", "997", "1000"))
        proof = root / contract / (contract + ".lean")
        proof.parent.mkdir()
        report = proof.with_suffix(".lean.trust.json")
        table = [([], []), (list(MARKET_GAS), list(MARKET_GAS.values()))] if current >= 20 else None
        roles = ["catalog", "effects0", "effects1", *(["schedule"] * 4 if table else []), "serves0", "serves1"]
        audit = self.role_report(["Client." + t for t in tags] + ["RoleLink." + t for t in roles])
        with patch.object(trust_suite, "ROOT", self.root), patch.object(trust_suite.subprocess, "run") as run, \
                patch("fixed_funding.proposal", return_value=table) as proposal:
            files = {p.name: p.read_text() for p in package.iterdir()}
            _, expected, body, binding, _ = fixed_roles.assemble(
                [(contract, contract, files)], ["coinX", "coinY"], ([96, 1], [2]), "native",
                products=rules, distinct=distinct, table=table)
            proof.write_text(expected + body + binding)
            release.dump(report, dict(audit, sourceProofSHA256=verifier.digest(proof)))
            market = cases[contract] = trust_suite.measured_market(root, current)
            run.assert_called_once_with([release.sys.executable, "-B", "scripts/hence_alpha.py", "link-roles",
                client["source"], package, "--token", "coinX", "--token", "coinY",
                "--product", *rules[0], "--product", *rules[1],
                *(["--distinct", "coinX", "coinY"] if distinct else []),
                *(["--funded"] if table else []), "--trust", "native", "--out", proof],
                cwd=self.root, check=True)
            if table:
                proposal.assert_called_once_with(contract, contract, files)
            else:
                proposal.assert_not_called()
        self.assertIn(f"v{current}", verify())
        if current == 20:
            self.check_pool_profiles(root, profile, verify)
        self.assertEqual(market["history"], "Timed.TokenHistory")
        self.assertEqual(market["dialogue"], "Timed.DialogueHistory")
        if current == 19:
            # Same public theorem names and dependencies. A freshly sealed v18
            # record must fail even if the v19 conclusion is added alongside it.
            old = release.measured_market_record(root, self.root, 18)
            self.assertNotIn("senderOnSuccess", old)
            self.assertEqual(old["assumptions"][-1],
                             "Product bounds apply to successful swaps with a sender different from the pool.")
            self.assertEqual(market, dict(old, senderOnSuccess="f.sender ≠ f.owner",
                                          assumptions=old["assumptions"][:-1]))
            with patch.dict(profile, format=20), self.assertRaisesRegex(ValueError, "catalog or ERC20 facts"):
                verify(20)
            with patch.dict(cases, DistinctMarket=old):
                with patch.dict(profile, format=18):
                    self.assertIn("v18", verify(18))
                with self.assertRaisesRegex(ValueError, "Mismatched DistinctMarket"):
                    verify()
            for change in (dict(assumptions=old["assumptions"]), dict(assumptions=[]),
                           dict(senderOnSuccess="f.sender = f.owner")):
                with patch.dict(market, change), self.assertRaisesRegex(ValueError, "Mismatched DistinctMarket"):
                    verify()
        if current < 19:
            self.assertNotIn("senderOnSuccess", market)
        else:
            self.assertEqual(market["senderOnSuccess"], "f.sender ≠ f.owner")
        if table:
            self.assertIn("client frame gas bounds", verify())
            self.assertEqual(market["frameGas"], MARKET_GAS)
            self.assertEqual(market["funding"], cases["Product"]["boundTokenEffects"]["funding"])
            for change in (dict(frameGas={}), dict(frameGas=dict.fromkeys(MARKET_GAS, 1)),
                           dict(funding="unconditional"), dict(facts={"native_decide": 11})):
                with self.subTest(change=change), patch.dict(market, change), self.assertRaisesRegex(
                        ValueError, "Mismatched DistinctMarket"):
                    verify()
        else:
            self.assertNotIn("frameGas", market)
            self.assertNotIn("funding", market)
        self.assertEqual(market["products"], [
            dict(property="Timed.ProductHistory", method=method, input=src, output=dst, fee=997, scale=1000)
            for method, src, dst, _, _ in rules])
        first, second = market["products"]
        for rows in ([first], [second, second], [second, first], [dict(first, fee=998), second]):
            with self.subTest(products=rows), patch.dict(market, products=rows), self.assertRaisesRegex(
                    ValueError, f"Mismatched {contract}"):
                verify()
        self.assertEqual(market["facts"], {"native_decide": 15 if table else 11})
        with patch.dict(market, dialogue="Timed.TokenHistory"), self.assertRaisesRegex(ValueError, "Mismatched"):
            verify()
        self.assertEqual(set(market["roles"]), {"coinX", "coinY"})
        with patch.dict(market, history="Timed.ThreadedRoles"), self.assertRaisesRegex(ValueError, "Mismatched"):
            verify()
        with patch.dict(client["facts"], native_decide=5), self.assertRaisesRegex(ValueError, "Mismatched"):
            verify()

        def reseal(text, data):
            proof.write_text(text)
            release.dump(report, dict(data, sourceProofSHA256=verifier.digest(proof)))
            market["files"] = {p.relative_to(root).as_posix(): verifier.digest(p) for p in (proof, report)}

        def rejects_link():
            with patch.object(trust_suite, "ROOT", self.root), patch.object(trust_suite.subprocess, "run"), \
                    patch("fixed_funding.proposal", return_value=table):
                with self.assertRaisesRegex(ValueError, "role delivery differs"):
                    trust_suite.measured_market(root, current)

        original = proof.read_text()
        if table:
            funded = "    funded [0] rc ic ∧\n"
            self.assertEqual(original.count(funded), 1)
            for change in ("", funded * 2, funded.replace("[0]", "[1]"), funded.replace("∧", "∨"),
                           funded.replace("rc", "Client.router"), funded.replace("ic", "Client.Safe")):
                with self.subTest(funded=change):
                    reseal(original.replace(funded, change) + (funded if not change else ""), audit)
                    with self.assertRaisesRegex(ValueError, "funded in DistinctMarket delivery"):
                        verify()
            methods, costs = table[1]
            for old, new in ((json.dumps(methods), json.dumps(methods[::-1])),
                             ("Timed.Calls.moveRows", "Timed.Calls.readRows"),
                             ("Timed.Calls.moveCosts", "Timed.Calls.readCosts"),
                             ("= some [] ∧", "= some [1] ∧"),
                             (str(costs), str(costs[:1])), (str(costs), str([0, costs[1]]))):
                with self.subTest(schedule=new):
                    self.assertEqual(original.count(old), 1)
                    reseal(original.replace(old, new), audit)
                    with self.assertRaisesRegex(ValueError, "frame schedule"):
                        verify()
            # A different positive cost must disagree with the manifest. Even
            # after updating it, replay checks both numbers against the input.
            for i, method in enumerate(methods):
                with self.subTest(method=method):
                    changed = costs.copy()
                    changed[i] -= 1
                    reseal(original.replace(str(costs), str(changed)), audit)
                    with self.assertRaisesRegex(ValueError, "Mismatched DistinctMarket"):
                        verify()
                    with patch.dict(market["frameGas"], {method: changed[i]}):
                        self.seal_trusted(profile)
                        rejects_link()
            # Missing facts are tested below for every role. Also reject
            # duplication and substitution when the count is unchanged.
            index = len(tags) + roles.index("schedule")
            rows = audit["additional"]
            for wrong in (rows[index + 1], dict(rows[index], name=rows[index]["name"].replace("schedule", "other"))):
                bad = rows.copy()
                bad[index] = wrong
                reseal(original, dict(audit, additional=bad))
                with self.assertRaisesRegex(ValueError, "catalog or ERC20 facts"):
                    verify()
            reseal(original, audit)

        ns = f"_root_.ClientDSL.{contract}"
        dialogue = f"    Timed.DialogueHistory [0] [0] pc {ns}.init targets images {ns}.methods ∧\n"
        self.assertEqual(original.count(dialogue), 1)
        products = [line for line in original.splitlines(keepends=True) if "Timed.ProductHistory " in line]
        self.assertEqual(len(products), 2)
        if distinct:
            apart = f"    Timed.DeployedApart [0] [0] pc {ns}.init {ns}.State.coinX {ns}.State.coinY ∧\n"
            self.assertEqual(original.count(apart), 1)
            row = dict(property="Timed.DeployedApart", left="coinX", right="coinY")
            self.assertEqual(market["distinct"], [row])
            for pairs in ([], [row, row], [dict(row, right="coinX")]):
                with self.subTest(pairs=pairs), patch.dict(market, distinct=pairs), self.assertRaisesRegex(
                        ValueError, "Mismatched DistinctMarket"):
                    verify()
            with patch.dict(client, source="examples/fixed/MeasuredMarket.lean"), self.assertRaisesRegex(
                    ValueError, "Invalid DistinctMarket inventory"):
                verify()
            reseal(original.replace(apart, ""), audit)
            rejects_link()
            for change in ("", apart * 2, apart.replace("coinY", "coinX"), apart.replace("∧", "∨"),
                           apart.replace(".init", ".other"), apart.replace("[0] [0]", "[0] [1]")):
                with self.subTest(change=change):
                    reseal(original.replace(apart, change), audit)
                    with self.assertRaisesRegex(ValueError, "Timed.DeployedApart"):
                        release.measured_market_record(root, self.root, current)
                    with self.assertRaisesRegex(ValueError, "Timed.DeployedApart"):
                        verify()
            with patch.dict(profile, format=17), self.assertRaisesRegex(ValueError, "Missing Fixed coverage"):
                verify(17)
        else:
            self.assertNotIn("distinct", market)
            # The old public statement and inventory must still replay at v16,
            # but must not satisfy v17 even when the files are freshly resealed.
            reseal(original.replace(dialogue + "".join(products), ""), audit)
            legacy = release.measured_market_record(root, self.root, 16)
            self.assertNotIn("dialogue", legacy)
            self.assertNotIn("products", legacy)
            with patch.dict(profile, format=16), patch.dict(cases, MeasuredMarket=legacy):
                self.assertIn("v16", verify(16))
                with self.assertRaisesRegex(ValueError, "Expected trusted v17"):
                    verify()
        for replacement in ("", dialogue.replace(".methods", ".other"),
                            dialogue.replace("[0] [0]", "[0] [9]"),
                            dialogue.replace("targets images", "targets [tokenBody]"),
                            dialogue.replace("∧", "∨")):
            with self.subTest(replacement=replacement):
                reseal(original.replace(dialogue, replacement), audit)
                with self.assertRaisesRegex(ValueError, "Timed.DialogueHistory"):
                    release.measured_market_record(root, self.root, current)
                with self.assertRaisesRegex(ValueError, "Timed.DialogueHistory"):
                    verify()
        # Keep the same proof bodies and reseal all digests. Even copying
        # a missing conjunct elsewhere cannot satisfy the public target.
        for i, line in enumerate(products):
            method, src, dst, _, _ = rules[i]
            for replacement in ("", line * 2, products[1 - i],
                                line.replace(f"methods[{i}]", f"methods[{1-i}]"),
                                line.replace(method, rules[1 - i][0]),
                                line.replace(f"State.{src} {ns}.State.{dst}", f"State.{dst} {ns}.State.{src}"),
                                line.replace("997 1000", "998 1000"), line.replace("997 1000", "997 1001"),
                                line.replace("[0] [0]", "[0] [9]"), line.replace("∧", "∨")):
                with self.subTest(method=method, replacement=replacement):
                    self.assertNotEqual(line, replacement)
                    reseal(original.replace(line, replacement) + (line if not replacement else ""), audit)
                    with self.assertRaisesRegex(ValueError, "Timed.ProductHistory"):
                        release.measured_market_record(root, self.root, current)
                    with self.assertRaisesRegex(ValueError, "Timed.ProductHistory"):
                        verify()
        for i in range(len(tags), len(audit["additional"])):
            with self.subTest(fact=i), self.assertRaisesRegex(ValueError, "catalog or ERC20 facts"):
                rows = audit["additional"].copy()
                rows.pop(i)
                reseal(original, dict(audit, additional=rows))
                verify()
        for old, new in [("Timed.TokenHistory", "Timed.ThreadedRoles"), ("[s.coinX, s.coinY]", "[s.coinY, s.coinX]"),
                         ("def tokenBody : Bytes := [2]", "def tokenBody : Bytes := [3]"),
                         ("Timed.TokenHistory [0] [0]", "Timed.TokenHistory [0] [9]")]:
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "Timed.TokenHistory"):
                self.assertIn(old, original)
                reseal(original.replace(old, new), audit)
                verify()
        reseal(original, audit)
        self.assertIn(f"v{current}", verify())
        market["clientAssumptions"] = abi
        for mutation in ({"target": 1}, {"target": False}, {"args": ["sender"]}, {"tag": 0}):
            with patch.dict(calls[0]["following"][2], mutation), self.assertRaisesRegex(ValueError, "interleaved calls"):
                release.dump(package / "assumptions.json", abi)
                client["files"]["assumptions.json"] = verifier.digest(package / "assumptions.json")
                verify()

    def test_v14_schedules(self):
        profile = self.fixed_v14()
        cases = profile["composition"]
        trusted = self.root / "artifacts/Trusted"
        src = trusted / "Product/TokenLink.lean"
        report = src.with_suffix(".lean.trust.json")
        data = json.loads(report.read_text())
        payload = src.read_text()

        def verify():
            return verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": 14})
        self.assertIn("v14", verify())
        with patch.dict(cases["Product"]["boundTokenEffects"]["frameGas"], {"sellX(uint256,uint256)": 1}), \
                self.assertRaisesRegex(ValueError, "Mismatched"):
            verify()
        for old, new in [("= some [123, 234, 345]", "= some [123, 234]"),
                         (".moveRows", ".readRows"), ("    funded [0] router inv ∧\n", "")]:
            with self.subTest(old=old):
                self.assertIn(old, payload)
                src.write_text(payload.replace(old, new))
                release.dump(report, dict(data, sourceProofSHA256=verifier.digest(src)))
                with self.assertRaises(ValueError):
                    release.product_record(trusted, self.root, 14)

    @patch.object(trust_suite, "TRUSTED_FORMAT", 13)
    def test_v13_requires_rules_and_bound_effects_and_values_in_both_deliveries(self):
        trusted = self.root / "artifacts/Trusted"
        profile = self.fixed_v5()
        profile["format"] = 13
        cases = profile["composition"]
        client, receipt, _, audit = self.collection_client(profile)
        proof, *_ = self.collection_proof(audit, self.token_declaration(
            "Delivery", "_root_.ClientDSL.Collection", "Client"))
        self.product_fixture(trusted, audit)
        with patch.object(trust_suite, "ROOT", self.root), patch.object(trust_suite.subprocess, "run") as run:
            cases["TokenLink"] = trust_suite.fixed_token(trusted)
            run.assert_called_once_with([release.sys.executable, "-B", "scripts/hence_alpha.py", "link-token",
                                        receipt["source"], client, "--creation", "backend/token.creation.hex",
                                        "--runtime", "backend/token.runtime.hex", "--trust", "native",
                                        "--out", proof], cwd=self.root, check=True)
            cases["Product"] = trust_suite.product(trusted)
            command = run.call_args.args[0]
            self.assertEqual(command[command.index("--rules") + 1], self.root / release.PRODUCT_RULES)
            self.assertNotIn("--sends", command)
            self.assertEqual(set(cases["Product"]["sends"]), {"sellX", "sellY"})

        def verify(version=12):
            return verifier.trusted_profile(self.root, self.seal_trusted(profile), {"TRUSTED_FORMAT": version})

        def replace(label, text):
            # Refresh every inventory, including the joint proof's own audit.
            path = trusted / label / "TokenLink.lean"
            report = path.with_suffix(".lean.trust.json")
            path.write_text(text)
            release.dump(report, dict(json.loads(report.read_bytes()), sourceProofSHA256=verifier.digest(path)))
            base = trusted if label == "TokenLink" else trusted / "Product"
            for name in (path, report):
                cases[label]["files"][name.relative_to(base).as_posix()] = verifier.digest(name)

        self.assertIn("v13", verify(13))
        path = self.root / release.PRODUCT_RULES
        rules = path.read_text()
        sources = cases["Product"]["sources"]
        self.assertEqual(sources[release.PRODUCT_RULES], verifier.digest(path))
        for text in (rules.replace("args.minX", "0"), rules.replace("sends sellY", "# sends sellY"),
                     rules + "\nconstant x\n"):
            path.write_text(text)
            sources[release.PRODUCT_RULES] = verifier.digest(path)
            with self.assertRaisesRegex(ValueError, "Product rules"):
                verify(13)
        path.write_text(rules)
        del sources[release.PRODUCT_RULES]
        with self.assertRaisesRegex(ValueError, "Mismatched Product"):
            verify(13)
        profile["format"] = 12
        self.assertIn("v12", verify())
        with self.assertRaisesRegex(ValueError, "trusted v10"):
            verify(10)
        legacy, prior = {}, {}
        for label, methods in (("TokenLink", ["collect"]), ("Product", ["supply", "sellX", "sellY"])):
            coverage = cases[label]["boundTokenEffects"]
            self.assertEqual(coverage["property"], "Timed.BoundTokenEffects")
            self.assertEqual(coverage["methods"], methods)
            self.assertIn("Calls.Ready", coverage["requires"])
            self.assertIn("Calls.Separated", coverage["requires"])
            self.assertIn("Calls.Covered", coverage["guarantee"])
            self.assertIn("tracked balances", coverage["guarantee"])
            self.assertEqual(coverage["readProperty"], "Timed.BoundTokenValues")
            self.assertIn("NoSends", coverage["views"])
            self.assertIn("Calls.Ready", coverage["views"])
            with patch.dict(coverage, views="all results certified"), self.assertRaisesRegex(ValueError, "Mismatched"):
                verify()
            original = (trusted / label / "TokenLink.lean").read_text()
            start = original.index("    Timed.BoundTokenEffects ")
            stop = original.index("    Timed.TotalWithCatalog ")
            read = original[original.index("    Timed.BoundTokenValues "):stop]
            prior[label] = original.replace(read, "")
            claim = original[start:stop]
            legacy[label] = original.replace(claim, "")
            for wrong in (prior[label], prior[label] + "/-\n" + read + "-/\n",
                          original.replace(read, read.replace("[0]", "[1]")),
                          original.replace(read, read.replace(".methods", ".wrong")),
                          legacy[label], legacy[label] + "/-\n" + claim + "-/\n",
                          original.replace(claim, claim.replace("[0]", "[1]")),
                          original.replace(claim, claim.replace(" requests targets", " requests")),
                          original.replace(claim, claim.replace("BoundTokenEffects", "AllTokenEffects")),
                          original.replace(claim, claim.replace(".methods", ".otherMethods")),
                          original.replace(claim, claim.replace(".slots", ".differentSlots")),
                          original.replace(" := TokenLink.verified", " := other")):
                with self.subTest(label=label, wrong=wrong):
                    replace(label, wrong)
                    with self.assertRaisesRegex(ValueError, "BoundTokenEffects"):
                        verify()
            replace(label, original)
            self.assertIn("v12", verify())
        for label, old in prior.items():
            replace(label, old)
            record = cases[label]["boundTokenEffects"]
            del record["readProperty"]
            record["views"] = "Read-only methods issue no mutable requests. This property does not establish view results."
        profile["format"] = 11
        self.assertIn("v11", verify(11))
        with self.assertRaisesRegex(ValueError, "trusted v12"):
            verify()
        for label, old in legacy.items():
            replace(label, old)
            del cases[label]["boundTokenEffects"]
        cases["Product"]["effects"] = "Ordered token transitions and logs under Calls.Ready and Calls.Covered."
        profile["format"] = 10
        self.assertIn("v10", verify(10))
        with self.assertRaisesRegex(ValueError, "trusted v12"):
            verify()

    def test_linked_profile(self):
        self.write("artifacts/manifest.json", json.dumps({"commit": self.revision, "linked": {}}))
        self.rehash()
        with self.assertRaisesRegex(ValueError, "--linked"):
            self.check()
        verifier.check_source(self.root, self.revision, verifier.snapshot(self.root), self.original, linked=True)

    def test_read_only_snapshot(self):
        delivered = self.root / "artifacts/LinkedV1"
        files = {"Proof.lean": b"x", "image.hex": b"ab", "manifest.json": b"{}"}
        release.write_linked(delivered, files)

        def change(*argv):
            self.assertEqual(argv[:3], ("scripts/pool_project.py", "examples/pools/projects/FullV1.hence", "--check"))
            snapshot = argv[-1]
            self.assertEqual(snapshot.parent, release.WORK)
            self.assertEqual(release.linked_package(snapshot), files)
            self.assertNotIn(str(self.root / "artifacts"), str(snapshot))
            (delivered / "Proof.lean").write_text("y")

        with (patch.object(check_linked, "run", side_effect=change),
              patch.object(release, "WORK", self.root / ".work")):
            with self.assertRaisesRegex(ValueError, "changed during verification"):
                check_linked.check_profile("V1", delivered.parent, True, False)
            self.assertEqual(list(release.WORK.iterdir()), [])

    def test_flash_uses_full_project(self):
        source = "examples/flash/FullFlash.hence"
        for check in (True,False):
            task, smoke = check_linked.commands("Flash", self.root, check)
            self.assertEqual(task[1], source)
            self.assertEqual(task[2], "--check" if check else "--out")
            self.assertEqual(smoke[1], source)

    def test_linked_export(self):
        evidence = []
        for profile in release.PROFILES:
            label = "Linked" + profile
            root = ".work/" + label + "/"
            self.write(root + "manifest.json", "{}")
            self.write(root + "runtime.hex", "0x00")
            self.write(root + "src/Example.lean", "def v := 4")
            self.write(root + ".lake/build/a.olean", "cache")
            self.write(root + "lake-manifest.json", "generated")
            files = release.linked_package(self.root / root)
            self.assertEqual(set(files), {"manifest.json", "runtime.hex", "src/Example.lean"})
            evidence.append(release.linked_evidence(label, files))

        def extract(lines):
            target = tempfile.TemporaryDirectory()
            self.addCleanup(target.cleanup)
            self.out = Path(target.name)
            return release.export_linked(self.root, self.out, lines)

        bundles = extract(evidence)
        self.assertEqual(set(bundles), set(release.PROFILES))
        for profile, item in bundles.items():
            folder = self.out / item["directory"]
            self.assertEqual(item["files"], 3)
            self.assertEqual((folder / "src/Example.lean").read_text(), "def v := 4")
            self.assertFalse((folder / ".lake").exists())
            self.assertFalse((folder / "lake-manifest.json").exists())
            self.assertIn(release.linked_evidence("Linked" + profile, release.linked_package(folder)), evidence)
        with self.assertRaisesRegex(ValueError, "Missing replay"):
            extract(evidence[:-1])
        source = self.root / ".work/LinkedV1"
        for name in ("src/Example.lean", "runtime.hex", "manifest.json"):
            p = source / name
            data = p.read_bytes()
            p.write_bytes(data + b" ")
            with self.assertRaisesRegex(ValueError, "changed LinkedV1"):
                extract(evidence)
            p.write_bytes(data)
        (source / "runtime.hex").unlink()
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            extract(evidence)
        (source / "runtime.hex").symlink_to("manifest.json")
        with self.assertRaisesRegex(ValueError, "Invalid linked package"):
            extract(evidence)

    def test_linked_evidence(self):
        self.assertEqual(release.verify_linkers(self.root, False), [])
        with self.assertRaisesRegex(SystemExit, "no deployment linker"):
            release.verify_linkers(self.root, True)
        self.write("scripts/check_linked.py", "")
        with self.assertRaisesRegex(SystemExit, "Incomplete deployment"):
            release.verify_linkers(self.root, True)
        self.write("scripts/check_linked.py", "raise SystemExit(2)")
        with self.assertRaisesRegex(SystemExit, "linker checks failed"):
            release.verify_linkers(self.root, False)

    def test_example_templates(self):
        self.write("examples/Price.hence", "")
        self.write("examples/tokens/Token.hence", "")
        for category in ("cells", "deferred"):
            for suffix in ("hence", "lean.in"):
                self.write(f"examples/{category}/{category.title()}.{suffix}", "")
        self.assertEqual({p.stem for p in release.example_sources(self.root)}, {"Price", "Cells", "Deferred"})
        self.write("examples/Deferred.hence", "")
        with self.assertRaisesRegex(ValueError, "duplicate"):
            release.example_sources(self.root)

    def test_replay_copy(self):
        for name in ("build/Token.olean", "replay/Token.olean", "build/Token.olean.private",
                     "replay/Token.olean.server"):
            with (self.subTest(name=name), tempfile.TemporaryDirectory() as tmp,
                  patch.object(check, "ROOT", Path(tmp)), patch.object(check, "LIB", Path(tmp) / "build")):
                check.LIB.mkdir()
                (check.LIB / "Token.olean").write_bytes(b"original")
                marks = check.freeze(Path(tmp) / "replay", [Path(tmp) / "Token.lean"])
                check.unchanged(marks)
                (Path(tmp) / name).write_bytes(b"modified")
                with self.assertRaisesRegex(SystemExit, "Module changed"):
                    check.unchanged(marks)

    def test_missing(self):
        (self.root / "artifacts/token.creation.hex").unlink()
        self.rehash()
        with self.assertRaisesRegex(ValueError, "missing artifacts/token.creation.hex"):
            self.check()

    def test_cache(self):
        self.write(".lake/build/Hence.olean", "")
        self.rehash()
        with self.assertRaisesRegex(ValueError, "unexpected .lake"):
            self.check()

    def test_link(self):
        (self.root / "artifacts/link").symlink_to("../Hence.lean")
        with self.assertRaisesRegex(ValueError, "Link or special"):
            self.check()


if __name__ == "__main__":
    unittest.main()
