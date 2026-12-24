"""Check both exit paths of the local CI runner without compiling a contract."""
import ast
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import beta_ci


class Evidence(unittest.TestCase):
    def test_exit_and_rerun(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            good = [sys.executable, "-c", "print('ok')"]
            bad = [sys.executable, "-c", "import sys; print('denied', file=sys.stderr); sys.exit(3)"]
            beta_ci.run("sample", [good], out)
            result = out / "sample.json"
            self.assertEqual(json.loads(result.read_text())["status"], "passed")
            with self.assertRaises(SystemExit) as error:
                beta_ci.run("sample", [good, bad, good], out)
            self.assertEqual(error.exception.code, 3)
            report = json.loads(result.read_text())
            self.assertEqual(report["status"], "failed")
            success, failure, pending = report["stages"]
            self.assertEqual(success["status"], "passed")
            self.assertEqual(failure["status"], "failed")
            self.assertEqual(pending["status"], "pending")
            log = (out / failure["log"]).read_bytes()
            self.assertEqual(log, b"denied\n")
            self.assertEqual(failure["sha256"], hashlib.sha256(log).hexdigest())

    def reports(self, dist, current):
        out = dist / "checks"
        out.mkdir(parents=True)
        archive = dist / beta_ci.archive_name()
        archive.write_bytes(b"trial")
        paths = []
        for suite, commands in beta_ci.SUITES.items():
            data = dict(suite=suite, status="passed", source=current, end=current, stages=[])
            if suite == "archive" or suite in beta_ci.INSTALLED:
                data["archive"] = dict(name=archive.name, sha256=beta_ci.digest(archive))
            for i, cmd in enumerate(commands):
                log = out / f"{suite}-{i}.log"
                # As core_suite.py says it, for a list of 100 checks.
                k, n = map(int, cmd[cmd.index("--part") + 1].split("/")) if "--part" in cmd else (0, 1)
                log.write_text(f"Part {k}/{n} of {cmd[cmd.index('--milestone') + 1]}: {len(range(k, 101, n))} of 100 checks succeeded, "
                               f"list {'0a' * 8}. Only all" if k else "ok")
                data["stages"].append(dict(command=cmd, status="passed", exit=0, log=log.name,
                                           sha256=beta_ci.digest(log)))
            path = out / f"{suite}.json"
            path.write_text(json.dumps(data))
            paths.append(path)
        return paths

    def test_reconcile(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            result = beta_ci.reconcile(paths, current)
            self.assertEqual(set(result["report_sha256"]), set(beta_ci.SUITES))
            for bad in (paths[:-1], [*paths, paths[0]]):
                with self.assertRaises(ValueError):
                    beta_ci.reconcile(bad, current)
            with self.assertRaises(ValueError):
                beta_ci.reconcile(paths, dict(current, dirty=True))
            path = Path(tmp) / "checks/archive.json"
            saved = path.read_text()
            for change in (dict(status="failed"), dict(end=dict(current, dirty=True)),
                           dict(source=dict(current, commit="abc")), dict(suite="engine"), dict(stages=[])):
                path.write_text(json.dumps(json.loads(saved) | change))
                with self.assertRaises(ValueError):
                    beta_ci.reconcile(paths, current)
            for change in (dict(status="running"), dict(exit=1), dict(log="other.log"), dict(command=["true"])):
                data = json.loads(saved)
                data["stages"][0].update(change)
                path.write_text(json.dumps(data))
                with self.assertRaises(ValueError):
                    beta_ci.reconcile(paths, current)
            path.write_text(saved)
            log = path.with_name("archive-0.log")
            log.write_bytes(b"other")
            with self.assertRaises(ValueError):
                beta_ci.validate(path, current)
            log.unlink()
            with self.assertRaises(FileNotFoundError):
                beta_ci.validate(path, current)

    def test_download_and_merge(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            packed = root / "packed"
            paths = self.reports(packed, current)
            summary = root / "summary/dist"
            # Only the archive job ships a complete dist directory.
            (summary / "checks").mkdir(parents=True)
            shutil.copy2(packed / beta_ci.archive_name(), summary)
            for f in (packed / "checks").glob("archive*"):
                shutil.copy2(f, summary / "checks")
            for suite in beta_ci.INSTALLED:
                replica = root / suite / "dist"
                shutil.copytree(summary, replica)
                report = replica / "checks/archive.json"
                beta_ci.validate(report, current)
                (replica / beta_ci.archive_name()).write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "digest mismatch"):
                    beta_ci.validate(report, current)
            # All other uploads contain just one report and its own logs.
            for path in paths:
                if path.stem != "archive":
                    shutil.copy2(path, summary / "checks")
                    for log in path.parent.glob(f"{path.stem}-*.log"):
                        shutil.copy2(log, summary / "checks")
            self.assertEqual(beta_ci.reconcile((summary / "checks").glob("*.json"), current),
                             beta_ci.reconcile(paths, current))

    def test_distinct_archives(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            other = Path(tmp) / "second"
            self.reports(other, current)
            archived = other / beta_ci.archive_name()
            path = other / "checks/protocols.json"
            paths = [path if p.stem == "protocols" else p for p in paths]
            beta_ci.reconcile(paths, current)
            archived.write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                beta_ci.reconcile(paths, current)
            data = json.loads(path.read_text())
            data["archive"]["sha256"] = beta_ci.digest(archived)
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "different npm archives"):
                beta_ci.reconcile(paths, current)

    def test_saved_measurements_alone_do_not_qualify(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            path = Path(tmp) / "checks/gas.json"
            data = json.loads(path.read_text())
            self.assertIn([*beta_ci.PY, "bench/beta_performance.py", ".work/beta-gas"],
                          [stage["command"] for stage in data["stages"]])
            data["stages"] = data["stages"][:1]
            self.assertEqual(data["stages"][0]["command"],
                             [*beta_ci.PY, "website/gas.py", "--qualify"])
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "incomplete stage list"):
                beta_ci.reconcile(paths, current)

    def test_linked_checks_are_mandatory(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            path = Path(tmp) / "checks/linked.json"
            with self.assertRaisesRegex(ValueError, "missing checks for linked"):
                beta_ci.reconcile([p for p in paths if p != path], current)
            data = json.loads(path.read_text())
            stages = data["stages"]
            commands = [row["command"][2:] for row in stages]
            self.assertCountEqual(commands, [
                ["scripts/test_storage_suffix.py"],
                ["scripts/test_storage_paths.py", "--recheck"],
                ["scripts/test_bounded_upgrade.py"],
                ["scripts/test_market_route_orders.py"],
                ["scripts/test_service_network.py"],
                ["scripts/test_protocol_cover.py", "--linked", "--engine", "market"],
                ["scripts/test_protocol_cover.py", "--linked", "--engine", "three-pool-linked"],
                ["scripts/test_three_pool_rebuild.py", "--rename", "--reverse", "--extend",
                 "--native-images", "--recheck"],
            ])
            for i, row in enumerate(stages):
                # A cheaper mode can also return zero with a valid log.
                weaker = [arg for arg in row["command"] if arg not in ("--linked", "--recheck")]
                changes = [dict(status="skipped"), dict(exit=1)]
                if weaker != row["command"]:
                    changes.append(dict(command=weaker))
                for change in changes:
                    with self.subTest(stage=i, change=change):
                        rows = [*stages[:i], row | change, *stages[i+1:]]
                        path.write_text(json.dumps(data | {"stages": rows}))
                        with self.assertRaises(ValueError):
                            beta_ci.reconcile(paths, current)
            path.write_text(json.dumps(data | {"stages": stages[:-1]}))
            with self.assertRaisesRegex(ValueError, "incomplete stage list"):
                beta_ci.reconcile(paths, current)

    def test_composition_and_compatibility(self):
        commands = [row[2:] for row in beta_ci.SUITES["compiler"]]
        self.assertIn(("untrusted/replay_alpha.py", "--compat"), commands)
        commands = [row[2:] for row in beta_ci.SUITES["cancun-programs"]]
        for stage in [
            ("scripts/test_affine_chain.py", "--linked", "--gas"),
            ("scripts/test_auto_share_ledger.py", "--linked", "--gas"),
            ("scripts/test_placement.py", "--wide", "--anvil"),
            ("scripts/test_flash_source.py",),
            ("scripts/test_land_flash.py", "--full", "--anvil"),
            ("scripts/test_publication.py", "--anvil"),
        ]:
            self.assertIn(stage, commands)
            self.assertLess(commands.index(("bench/toolchain.py", "--only", "anvil")),
                            commands.index(stage))
        self.assertLess(commands.index(("bench/toolchain.py", "--only", "solc")),
                        commands.index(("scripts/test_publication.py", "--anvil")))

    def test_market_edit_requires_execution_and_replay(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            path = Path(tmp) / "checks/cancun-market.json"
            data = json.loads(path.read_text())
            stages = data["stages"]
            commands = [row["command"][2:] for row in stages]
            self.assertIn(["scripts/test_market_input_limit.py", "--anvil"], commands)
            sale = ["scripts/test_market_sale_limit.py", "--anvil", "--model"]
            self.assertIn(sale, commands)
            row = stages[commands.index(sale)]
            for flag in ("--model", "--anvil"):
                with self.subTest(missing=flag):
                    row["command"] = [*beta_ci.PY, *(x for x in sale if x != flag)]
                    path.write_text(json.dumps(data))
                    with self.assertRaisesRegex(ValueError, "command changed"):
                        beta_ci.reconcile(paths, current)

    def test_properties_required(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            path = Path(tmp) / "checks/properties.json"
            with self.assertRaisesRegex(ValueError, "missing checks for properties"):
                beta_ci.reconcile([p for p in paths if p != path], current)
            # A zero exit from just one pair must not count for another pair.
            data = json.loads(path.read_text())
            stages = data["stages"]
            commands = [stage["command"] for stage in stages]
            self.assertCountEqual(commands, [
                [*beta_ci.PY, "untrusted/property_pairs.py", "--only", name]
                for name in ("supply", "vault", "stable")
            ])
            for i, row in enumerate(stages):
                with self.subTest(command=row["command"]):
                    changes = [{"command": commands[i-1]}, {"status": "skipped"}]
                    for change in changes:
                        rows = [*stages[:i], row | change, *stages[i+1:]]
                        path.write_text(json.dumps(data | {"stages": rows}))
                        with self.assertRaises(ValueError):
                            beta_ci.reconcile(paths, current)
            path.write_text(json.dumps(data | {"stages": stages[:-1]}))
            with self.assertRaisesRegex(ValueError, "incomplete stage list"):
                beta_ci.reconcile(paths, current)
            path.write_text(json.dumps(data | {"archive": None}))
            with self.assertRaisesRegex(ValueError, "archive digest mismatch"):
                beta_ci.reconcile(paths, current)

    def test_incomplete_holdout_run(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            for name, command in (("holdouts", ["bash", "npm/holdouts.sh"]),
                                  ("holdouts-third", ["bash", "npm/holdouts.sh", "--third"])):
                path = Path(tmp) / f"checks/{name}.json"
                with self.assertRaisesRegex(ValueError, f"missing checks for {name}"):
                    beta_ci.reconcile([p for p in paths if p != path], current)
                saved = path.read_text()
                data = json.loads(saved)
                self.assertEqual(data["stages"].pop()["command"], command)
                path.write_text(json.dumps(data))
                with self.assertRaisesRegex(ValueError, "incomplete stage list"):
                    beta_ci.reconcile(paths, current)
                path.write_text(saved)

    def test_the_parts_of_a_milestone_belong_together(self):
        for name, n in beta_ci.PARTS.items():
            with self.subTest(name), TemporaryDirectory() as tmp:
                paths = {path.stem: path for path in self.reports(Path(tmp), dict(commit="f00", dirty=False))}
                beta_ci.together(paths)
                log = paths[f"core-{name}-{n}"].with_name(f"core-{name}-{n}-1.log")
                good = log.read_text()
                for bad, message in ((good.replace("0a0a", "0b0b", 1), "do not make up"), (good.replace("of 100", "of 101"), "do not make up"),
                                     (good.replace(f": {len(range(n, 101, n))} of", ": 1 of"), "do not make up"),
                                     (good.replace(f"Part {n}/", "Part 1/"), "does not say"), ("ok", "does not say"), (good + "\n" + good, "does not say")):
                    log.write_text(bad)
                    with self.assertRaisesRegex(ValueError, message):
                        beta_ci.together(paths)
        # The suites divide a milestone as core_suite.py does: each part exactly once.
        for name in beta_ci.READY:
            parts = [command[-1] for suite, commands in beta_ci.SUITES.items() for command in commands
                     if "--milestone" in command and command[command.index("--milestone") + 1] == name]
            n = beta_ci.PARTS.get(name)
            self.assertEqual(parts, [f"{k}/{n}" for k in range(1, n + 1)] if n else [name])

    def test_core_library_runs_on_every_push(self):
        self.assertLessEqual({"core-library", "core-backend"}, set(beta_ci.jobs(False)["checks"]))
        # One stage builds the modules that the next one imports.
        self.assertEqual([row[-1] for row in beta_ci.SUITES["core-library"][1:11]],
                         ["scripts/test_core_library.py", "tests/CoreMath.lean", "tests/CoreArith.lean",
                          "tests/CoreSolver.lean", "tests/CoreSeal.lean", "tests/CoreAbi.lean",
                          "tests/CoreShared.lean", "tests/CoreFollow.lean", "tests/CoreSearch.lean", "scripts/test_core_math.py"])

    def test_every_core_test_belongs_to_a_suite(self):
        """The streams add tests for the parts that they build. One that no job runs is forgotten."""
        used = {word for commands in beta_ci.SUITES.values() for command in commands for word in command}
        # The workflow runs this one before all suites.
        used.add("untrusted/test_core_suite.py")
        found = [str(path.relative_to(beta_ci.ROOT)) for folder, name in (
            ("scripts", "test_core_*.py"), ("untrusted", "test_core_*.py"),
            ("untrusted", "core_[ms]*.py"), ("tests/core", "**/test_*.py"), ("tests", "Core*.lean"))
            for path in (beta_ci.ROOT / folder).glob(name)]
        self.assertGreater(len(found), 20)
        self.assertEqual(sorted(set(found) - used), [])

    def test_no_script_starts_another_lean(self):
        """Outside of a project elan takes its default version and downloads it. A start has to name its folder."""
        found = []
        for path in subprocess.run(["git", "ls-files", "*.py"], cwd=beta_ci.ROOT, capture_output=True, text=True, check=True).stdout.split():
            # check.py enters the repository first, and the experiments are closed.
            if path == "scripts/check.py" or path.startswith("experiment/"):
                continue
            for call in ast.walk(ast.parse((beta_ci.ROOT / path).read_text())):
                if (isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and call.args
                        and call.func.attr in ("run", "Popen", "check_output", "check_call", "call")
                        and isinstance(call.args[0], ast.List)
                        and {x.value for x in call.args[0].elts if isinstance(x, ast.Constant)} & {"lean", "lake", "leanchecker"}
                        and not any(k.arg == "cwd" for k in call.keywords)):
                    found.append(f"{path}:{call.lineno}")
        self.assertEqual(found, [])

    def test_the_corpus_is_a_report(self):
        self.assertLessEqual({"core-corpus", "spec-properties", "spec-upgrades"}, set(beta_ci.jobs(False)["checks"]))
        _, main, migrated = beta_ci.SUITES["core-corpus"]
        self.assertEqual(migrated[:len(main)], main)
        self.assertGreater(len(migrated), len(main) + 20)

    def test_the_engine_is_compiled_before_its_driver_starts(self):
        starts = ("untrusted/core_suite.py", "untrusted/core_small.py", "bench/core_packages.py", "scripts/core_corpus.py",
                  "tests/core/spec/test_properties.py", "scripts/test_core_native.py", "scripts/test_core_trust.py", "scripts/test_core_text.py",
                  "scripts/test_core_joins.py", "scripts/test_core_keys.py", "scripts/test_core_short.py", "scripts/test_core_strings.py",
                  "scripts/test_core_callees.py", "scripts/test_core_placement.py", "scripts/test_core_balance.py", "scripts/test_core_division.py", "scripts/test_core_names.py",
                  "untrusted/core_mutants.py", "scripts/test_core_mutants.py", "scripts/test_core_examples.py")
        found = 0
        for name, commands in beta_ci.SUITES.items():
            for i, command in enumerate(commands):
                if any(x in command for x in starts):
                    self.assertIn(beta_ci.ENGINE, commands[:i], name)
                    found += 1
        self.assertGreater(found, len(beta_ci.CORE))

    def test_stable_jobs_cover_every_variant_once(self):
        source = (beta_ci.ROOT / "scripts/beta_pools.py").read_text()
        edits = re.findall(r'^    "(\w+)": \[', source.split("EDITS = {", 1)[1].split("\n}", 1)[0], re.M)
        self.assertIn('CASES = ("baseline", *EDITS, "combined")', source)
        found, folders = [], []
        for name, commands in beta_ci.SUITES.items():
            if name.startswith("stable-"):
                install, command = commands
                self.assertEqual(install, beta_ci.ANVIL)
                script, full, out, folder, only, *cases = command[2:]
                self.assertEqual((script, full, out, only), ("scripts/beta_pools.py", "--full", "--out", "--only"))
                found += cases
                folders.append(folder)
        self.assertCountEqual(found, ["baseline", *edits, "combined"])
        self.assertEqual(len(found), 8)
        self.assertEqual(len(set(folders)), len(folders))

    def test_workflow_runs_every_suite(self):
        every = beta_ci.jobs(True)
        self.assertCountEqual([*every["checks"], *every["installed"], "archive"], beta_ci.SUITES)
        self.assertLessEqual(set(beta_ci.jobs(False)["checks"]), set(every["checks"]))
        for commands in beta_ci.SUITES.values():
            # A job that needs Anvil installs the pinned version first.
            if any("--anvil" in c for c in commands):
                self.assertEqual(commands[0], beta_ci.ANVIL)
        workflow = (beta_ci.ROOT / ".github/workflows/beta.yml").read_text()
        for name in ("checks", "installed"):
            self.assertEqual(workflow.count(f"suite: ${{{{ fromJSON(needs.plan.outputs.{name}) }}}}"), 1)
        self.assertIn("needs: [plan, archive, check, installed]", workflow)

    def test_archive_replacement(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp) / "cli.tgz"
            write = [sys.executable, "-c", "import sys; open(sys.argv[1], 'w').write(sys.argv[2])", str(archive)]
            with self.assertRaisesRegex(SystemExit, "Archive changed"):
                beta_ci.run("archive", [[*write, "original"], [*write, "other"]], Path(tmp), archive)
            report = json.loads((Path(tmp) / "archive.json").read_text())
            self.assertEqual(report["status"], "failed")
            self.assertEqual(report["archive"]["sha256"], hashlib.sha256(b"original").hexdigest())


if __name__ == "__main__":
    unittest.main()
