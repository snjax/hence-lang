"""Check both exit paths of the local CI runner without compiling a contract."""
import ast
import gzip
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

sys.path[:0] = [str(beta_ci.ROOT / "scripts"), str(beta_ci.ROOT / "npm")]
import core_corpus
import repack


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
                name = cmd[cmd.index("--milestone") + 1] if "--milestone" in cmd else ""
                k, n = map(int, cmd[cmd.index("--part") + 1].split("/")) if name and "--part" in cmd else (0, 1)
                log.write_text(f"Part {k}/{n} of {name}: {len(range(k, 101, n))} of 100 checks succeeded, list {'0a' * 8}. Packages {'0c' * 8}. Only all" if k else
                               f"Packages of {name}: 2 built and verified, digest {'0c' * 8}. They decide" if "--build" in cmd and name else "ok")
                if "bench/core_packages.py" in cmd:
                    log.write_text("".join(f"Measured {item} from packages {'0c' * 8}.\n" for item in ("exchange", "factory", "pool")))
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
            path = other / "checks/round.json"
            paths = [path if p.stem == "round" else p for p in paths]
            beta_ci.reconcile(paths, current)
            archived.write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                beta_ci.reconcile(paths, current)
            data = json.loads(path.read_text())
            data["archive"]["sha256"] = beta_ci.digest(archived)
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "different npm archives"):
                beta_ci.reconcile(paths, current)

    def test_every_stage_is_required(self):
        current = dict(commit="f00", dirty=False)
        with TemporaryDirectory() as tmp:
            paths = self.reports(Path(tmp), current)
            for path in paths:
                with self.subTest(path.stem):
                    with self.assertRaisesRegex(ValueError, f"missing checks for {path.stem}"):
                        beta_ci.reconcile([p for p in paths if p != path], current)
                    saved = path.read_text()
                    data = json.loads(saved)
                    rows = data["stages"]
                    # A cheaper command can also succeed with a valid log.
                    for bad, message in ((rows[:-1], "incomplete stage list"), ([*rows[:-1], rows[-1] | dict(status="skipped")], "missing, failed or changed"),
                                         ([*rows[:-1], rows[-1] | dict(command=rows[-1]["command"][:-1])], "command changed")):
                        path.write_text(json.dumps(data | dict(stages=bad)))
                        with self.assertRaisesRegex(ValueError, message):
                            beta_ci.reconcile(paths, current)
                    path.write_text(saved)

    def test_gas_uses_the_packages_of_each_milestone(self):
        with TemporaryDirectory() as tmp:
            paths = {path.stem: path for path in self.reports(Path(tmp), dict(commit="f00", dirty=False))}
            log = paths["core-gas"].with_name(f"core-gas-{len(beta_ci.SUITES['core-gas']) - 1}.log")
            good = log.read_text()
            beta_ci.together(paths)
            for item in ("pool", "factory", "exchange"):
                used = f"Measured {item} from packages {'0c' * 8}."
                log.write_text(good.replace(used, used.replace("0c", "0d")))
                with self.assertRaisesRegex(ValueError, f"measured {item} from other packages"):
                    beta_ci.together(paths)
                log.write_text(good.replace(used, ""))
                with self.assertRaisesRegex(ValueError, "core-gas does not say"):
                    beta_ci.together(paths)

    def test_the_parts_of_a_milestone_belong_together(self):
        for name, n in beta_ci.PARTS.items():
            with self.subTest(name), TemporaryDirectory() as tmp:
                paths = {path.stem: path for path in self.reports(Path(tmp), dict(commit="f00", dirty=False))}
                beta_ci.together(paths)
                log = paths[f"core-{name}-{n}"].with_name(f"core-{name}-{n}-1.log")
                good = log.read_text()
                for bad, message in ((good.replace("0a0a", "0b0b", 1), "do not make up"), (good.replace("of 100", "of 101"), "do not make up"),
                                     (good.replace(f": {len(range(n, 101, n))} of", ": 1 of"), "do not make up"),
                                     (good.replace(f"Part {n}/", "Part 1/"), "does not say"), ("ok", "does not say"), (good + "\n" + good, "does not say"),
                                     (good.replace(f": {len(range(n, 101, n))} of", ": 0 of"), "nothing to check"),
                                     # Another part cannot know what this one has proved for itself, or for other packages.
                                     (good.replace("0c0c", "0d0d", 1), "checked other packages"),
                                     (good.replace(f"Packages {'0c' * 8}.", "Packages built by this part."), "does not say")):
                    self.assertNotEqual(bad, good)
                    log.write_text(bad)
                    with self.assertRaisesRegex(ValueError, message):
                        beta_ci.together(paths)
                log.write_text(good)
                made = paths[f"core-{name}-packages"].with_name(f"core-{name}-packages-1.log")
                for bad, message in ((made.read_text().replace("0c0c", "0d0d", 1), "checked other packages"), ("ok", "does not say")):
                    made.write_text(bad)
                    with self.assertRaisesRegex(ValueError, message):
                        beta_ci.together(paths)
        # The suites divide a milestone as core_suite.py does: each part exactly once.
        for name in beta_ci.READY:
            parts = [command[command.index("--milestone") + 2:len(command) - 2 * ("--hours" in command)] for suite, commands in beta_ci.SUITES.items() for command in commands
                     if "--milestone" in command and command[command.index("--milestone") + 1] == name]
            n, stock = beta_ci.PARTS.get(name), ("--packages", f"dist/packages/{name}")
            self.assertEqual(parts, [("--build", *stock), *(("--part", f"{k}/{n}", *stock) for k in range(1, n + 1))] if n else [()])

    def test_core_library_runs_on_every_push(self):
        self.assertLessEqual({"core-library", *beta_ci.SMALL, "core-formulas", "core-faults", "core-backend"}, set(beta_ci.jobs(False)["checks"]))
        # The first stage builds the modules that the others import.
        stages = [row[-1] for row in beta_ci.SUITES["core-library"]]
        first = stages.index("scripts/test_core_library.py")
        self.assertTrue(all(i > first for i, x in enumerate(stages) if x.startswith("tests/Core")))

    def test_the_jobs_share_all_small_sources(self):
        """Each part once, with the same limits. A run of every part has every source."""
        rows = [command[command.index("untrusted/core_small.py") + 1:] for suite, commands in beta_ci.SUITES.items() for command in commands
                if "untrusted/core_small.py" in command and "--folder" not in command]
        n = len(beta_ci.SMALL)
        self.assertEqual(rows, [("--seconds", "3600", "--jobs", "3", "--part", f"{k}/{n}") for k in range(1, n + 1)])
        self.assertEqual([len(beta_ci.SUITES[name]) for name in beta_ci.SMALL], [2] * n)

    def test_every_core_test_belongs_to_a_suite(self):
        """A new part of the engine comes with its own test. One that no job runs is forgotten."""
        used = {word for commands in beta_ci.SUITES.values() for command in commands for word in command}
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
            # The experiments are closed.
            if path.startswith(("experiment/", "independent/")):
                continue
            for call in ast.walk(ast.parse((beta_ci.ROOT / path).read_text())):
                if (isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and call.args
                        and call.func.attr in ("run", "Popen", "check_output", "check_call", "call")
                        and isinstance(call.args[0], ast.List)
                        and {x.value for x in call.args[0].elts if isinstance(x, ast.Constant)} & {"lean", "lake", "leanchecker"}
                        and not any(k.arg == "cwd" for k in call.keywords)):
                    found.append(f"{path}:{call.lineno}")
        self.assertEqual(found, [])

    def test_the_corpus_belongs_to_every_push(self):
        self.assertLessEqual({"core-corpus", "spec-properties", "spec-upgrades"}, set(beta_ci.jobs(False)["checks"]))
        self.assertGreater(len(core_corpus.CORPUS), 80)

    def test_the_engine_is_compiled_before_its_driver_starts(self):
        starts = ("untrusted/core_suite.py", "untrusted/core_small.py", "bench/core_packages.py", "scripts/core_corpus.py", "scripts/test_core_corpus.py",
                  "tests/core/spec/test_properties.py", "scripts/test_core_native.py", "scripts/test_core_trust.py", "scripts/test_core_planted.py", "scripts/test_core_text.py",
                  "scripts/test_core_joins.py", "scripts/test_core_kept.py", "scripts/test_core_shared.py", "scripts/test_core_keys.py", "scripts/test_core_short.py", "scripts/test_core_strings.py",
                  "scripts/test_core_callees.py", "scripts/test_core_little.py", "scripts/test_core_placement.py", "scripts/test_core_open.py", "scripts/test_core_unlocked.py", "scripts/test_core_apart.py", "scripts/test_core_repeat.py", "scripts/test_core_balance.py", "scripts/test_core_division.py", "scripts/test_core_names.py", "scripts/test_core_theorem.py",
                  "untrusted/core_mutants.py", "scripts/test_core_mutants.py", "scripts/test_core_counts.py", "scripts/test_core_examples.py", "scripts/test_core_forks.py")
        found = 0
        for name, commands in beta_ci.SUITES.items():
            for i, command in enumerate(commands):
                if any(x in command for x in starts):
                    self.assertIn(beta_ci.ENGINE, commands[:i], name)
                    found += 1
        self.assertGreater(found, len(beta_ci.CORE))

    def test_anvil_is_installed_before_its_callers(self):
        # Some tests start the node directly, with no --anvil flag.
        for suite, commands in beta_ci.SUITES.items():
            for i, command in enumerate(commands):
                if command[:2] != beta_ci.PY:
                    continue
                path = beta_ci.ROOT / command[2]
                calls_node = any(isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                                 and node.func.attr == "anvil" for node in ast.walk(ast.parse(path.read_bytes())))
                if calls_node or "--anvil" in command:
                    with self.subTest(suite=suite, script=command[2]):
                        self.assertTrue(any(step in beta_ci.ANVIL_INSTALLERS for step in commands[:i]),
                                        "install the pinned Anvil before this stage")

    def test_workflow_runs_every_suite(self):
        every = beta_ci.jobs(True)
        self.assertCountEqual([*(suite for suites in every.values() for suite in suites), "archive"], beta_ci.SUITES)
        for some in beta_ci.jobs(), beta_ci.jobs(nightly=True):
            for kind in every:
                self.assertLessEqual(set(some[kind]), set(every[kind]))
                # GitHub refuses a matrix without an entry. Pushes have no job for installed checks.
                self.assertTrue(some[kind] or kind == "installed")
            # Every check that takes packages waits for the jobs that make them.
            made = {f"dist/packages/{beta_ci.MADE[x][0]}" for x in some["packages"]}
            taken = {kind: {word for x in some[kind] for command in beta_ci.SUITES[x] for flag, word in zip(command, command[1:]) if flag == "--packages"}
                     for kind in some}
            self.assertEqual(taken, dict(packages=made, parts=made, checks=set(), installed=set()))
        workflow = (beta_ci.ROOT / ".github/workflows/beta.yml").read_text()
        for name in every:
            self.assertEqual(workflow.count(f"suite: ${{{{ fromJSON(needs.plan.outputs.{name}) }}}}"), 1)
        self.assertIn("needs: [plan, archive, packages, parts, check, installed]", workflow)
        self.assertIn("needs: [plan, engine, packages]", workflow)
        # The jobs that prove something take the compiled engine from one job, and the archive compiles its own.
        self.assertIn("needs: [plan, engine]", workflow)
        self.assertEqual(workflow.count("name: hence-${{ github.run_id }}-engine"), 4)

    def test_a_nightly_run_leaves_out_what_is_not_ready(self):
        every, night = beta_ci.jobs(True), beta_ci.jobs(nightly=True)
        pending = {job for job, (name, *_) in (beta_ci.MADE | beta_ci.CORE).items() if not beta_ci.READY[name] or name in beta_ci.RELEASE}
        self.assertEqual({job for kind in every for job in set(every[kind]) - set(night[kind])}, pending)
        self.assertEqual(night["installed"], every["installed"])
        for kind, some in beta_ci.jobs().items():
            self.assertLessEqual(set(some), set(night[kind]))

    def test_only_the_complete_proof_of_three_pool_may_take_longer(self):
        longer = {suite: command[command.index("--hours") + 1] for suite, commands in beta_ci.SUITES.items() for command in commands if "--hours" in command}
        self.assertEqual(longer, {"core-three-pool-packages": "5", "core-three-pool-1": "5"})
        # GitHub can start one job of a matrix again, if its failure has not cancelled the others.
        workflow = (beta_ci.ROOT / ".github/workflows/beta.yml").read_text()
        self.assertEqual(workflow.count("fail-fast: false"), workflow.count("matrix:"))

    def test_three_pool_runs_for_a_release_only(self):
        """Also when it is ready. Its complete proof would take hours of every push."""
        ready = subprocess.run([sys.executable, "-B", "-c", "import json, pathlib, sys; read = pathlib.Path.read_text\n"
                                "def all_ready(path):\n    text = read(path)\n    return text.replace('\"ready\": false', '\"ready\": true') if path.name == 'milestones.json' else text\n"
                                "pathlib.Path.read_text = all_ready\nimport beta_ci\n"
                                "print(json.dumps([beta_ci.READY, beta_ci.jobs(), beta_ci.jobs(nightly=True), beta_ci.jobs(True)]))"],
                               cwd=beta_ci.ROOT / "untrusted", capture_output=True, text=True, check=True).stdout
        ready, push, night, every = json.loads(ready)
        self.assertTrue(all(ready.values()))
        found = lambda jobs: [job for kind in jobs.values() for job in kind if "three-pool" in job or job == "core-gas"]
        self.assertEqual((found(push), found(night), len(found(every))), ([], [], 2 + beta_ci.PARTS["three-pool"]))
        # The jobs of a push that divide the paths of all long contracts leave out this one.
        for job in beta_ci.FIRST:
            self.assertEqual(beta_ci.SUITES[job][-1][-2:], ("--without", "three-pool"))
        # The first part of a milestone has nothing but the long proofs, and a push leaves them to the nightly run.
        self.assertEqual({job for job in push["parts"] if not job.endswith("-2")}, set())
        self.assertIn("core-slice-1", night["parts"])

    def cache(self, workflow, setup):
        """Checks that only a push and a pull request can start with a stored engine, and returns the key."""
        self.assertNotRegex(setup, r"(?i)\bcache\b")
        steps = re.split(r"^ +- ", workflow, flags=re.M)
        step, = (x for x in steps if re.search(r"(?i)uses:.*cache|\bcache:|restore-keys", x))
        found = re.fullmatch(r"if: github\.event_name == 'push' \|\| github\.event_name == 'pull_request'\n +uses: actions/cache@v\d+\n +with:\n +path: \.lake/build\n +key: (.*)\n(?: +#.*\n)*", step)
        self.assertIsNotNone(found, step)
        return found[1]

    def test_no_candidate_takes_the_engine_from_a_cache(self):
        workflow = (beta_ci.ROOT / ".github/workflows/beta.yml").read_text()
        setup = (beta_ci.ROOT / ".github/actions/beta-setup/action.yml").read_text()
        key = self.cache(workflow, setup)
        # The key covers everything that Lake and core_native.py read.
        named = re.fullmatch(r"engine-ubuntu-24\.04-\$\{\{ hashFiles\((.*)\) \}\}", key)[1]
        named = [x.strip("' ") for x in named.split(",")]
        for path in "Hence.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/core_native.py":
            self.assertIn(path, named)
            self.assertTrue((beta_ci.ROOT / path).is_file())
        self.assertIn("Hence/**", named)
        for file in (beta_ci.ROOT / "Hence/Core").rglob("*.lean"):
            self.assertNotIn("include_str", file.read_text(), file)
        # The check above notices each way in which a release candidate could get a stored engine.
        only = "if: github.event_name == 'push' || github.event_name == 'pull_request'\n"
        self.assertEqual(workflow.count(only), 1)
        native = "      - run: python3 -B scripts/core_native.py\n"
        self.assertEqual(workflow.count(native), 1)
        restore = "      - uses: actions/cache/restore@v6\n        with:\n          path: .lake/build\n          key: any\n"
        for name, text, action in (
                ("a candidate too", workflow.replace(only, only[:-1] + " || github.event_name == 'workflow_dispatch'\n"), setup),
                ("the nightly run beside them", workflow.replace(only, only[:-1] + " || github.event_name == 'schedule'\n"), setup),
                ("the nightly run too", workflow.replace(only, "if: github.event_name != 'workflow_dispatch'\n"), setup),
                ("always", workflow.replace("- " + only + " " * 8, "- "), setup),
                ("a second step", workflow.replace(native, restore + native), setup),
                ("a similar key", re.sub(r"( +)(key: engine.*\n)", r"\1\2\1restore-keys: engine-\n", workflow), setup),
                ("in the setup of all jobs", workflow, setup + "    - uses: actions/cache@v6\n")):
            with self.subTest(name):
                self.assertNotEqual((text, action), (workflow, setup))
                with self.assertRaises((AssertionError, ValueError)):
                    self.cache(text, action)

    def test_archive_replacement(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp) / "cli.tgz"
            write = [sys.executable, "-c", "import sys; open(sys.argv[1], 'w').write(sys.argv[2])", str(archive)]
            with self.assertRaisesRegex(SystemExit, "Archive changed"):
                beta_ci.run("archive", [[*write, "original"], [*write, "other"]], Path(tmp), archive)
            report = json.loads((Path(tmp) / "archive.json").read_text())
            self.assertEqual(report["status"], "failed")
            self.assertEqual(report["archive"]["sha256"], hashlib.sha256(b"original").hexdigest())

    def test_same_bytes_from_every_compressor(self):
        for size in (0, 1, repack.BLOCK, repack.BLOCK + 1, 200_000):
            data = (b"hence" * size)[:size]
            with TemporaryDirectory() as tmp:
                digests = set()
                for level in (1, 9):
                    path = Path(tmp) / f"{level}.tgz"
                    path.write_bytes(gzip.compress(data, level, mtime=level))
                    digests.add(repack.repack(path))
                    self.assertEqual(gzip.decompress(path.read_bytes()), data)
                self.assertEqual(len(digests), 1)


if __name__ == "__main__":
    unittest.main()
