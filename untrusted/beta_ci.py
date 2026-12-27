"""Run a beta check or reconcile all checks on one clean revision. Reports are never proof inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import core_solvers

ROOT = Path(__file__).resolve().parents[1]
PY = (sys.executable, "-Bu")
TOOLS = (*PY, "bench/toolchain.py")
ANVIL = (*TOOLS, "--only", "anvil")
CAST = (*ANVIL, "--only", "cast")
ANVIL_INSTALLERS = (ANVIL, CAST, TOOLS)
# GitHub ends a job after six hours. These milestones have several jobs. One builds and proves the packages of the milestone,
# the others wait for it and divide the checks. `summary` accepts them only together. The numbers are a guess until each has
# run on GitHub.
PARTS = {"slice": 4, "three-pool": 8, "uniswap-v1": 6}
# The gas job takes these workloads from the same build as the parts.
MEASURED = {"three-pool": ("pool",), "uniswap-v1": ("exchange", "factory")}
# The complete proof of ThreePool is one process that nothing can divide. Its paths add up to more than seven hours of one
# thread, so it belongs to a release candidate only, on a machine with many threads. The gas comparison needs its package.
RELEASE = {"three-pool", "gas"}
# Hours for one command of a suite, instead of the three that core_suite.py allows. These two jobs have the complete proof of
# ThreePool. Like every job of a matrix each can be started again alone.
HOURS = {"core-three-pool-packages": 5, "core-three-pool-1": 5}
# At least one job for each Core milestone, so a new one cannot be left out. Each fails until its milestone is ready and passes.
READY = {row["id"]: row["ready"] for row in json.loads((ROOT / "tests/core/milestones.json").read_text())["milestones"]}
MADE = {f"core-{name}-packages": (name, "--build", "--packages", f"dist/packages/{name}") for name in PARTS}
CORE = {f"core-{name}" + (f"-{k}" if name in PARTS else ""):
        (name, *(("--part", f"{k}/{PARTS[name]}", "--packages", f"dist/packages/{name}") if name in PARTS else ()))
        for name in READY for k in range(1, PARTS.get(name, 1) + 1)}
for some in MADE, CORE:
    some |= {job: (*some[job], "--hours", str(hours)) for job, hours in HOURS.items() if job in some}
# The suites that take packages from such a job, and so wait for it.
WAIT = {*(job for job, (name, *_) in CORE.items() if name in PARTS), "core-gas"}
INSTALLED = {"round"}
FIRST = "core-first-1", "core-first-2", "core-first-3"
SMALL = "core-small-1", "core-small-2"
# Every push runs these and the ready Core milestones. Of a divided one it runs the second part, since the first has only the
# complete proofs of the long contracts. A release candidate runs all suites, and a nightly run those that can pass today.
PUSH = (*(job for job, (name, *_) in {**MADE, **CORE}.items()
          if READY[name] and name not in RELEASE and (name not in PARTS or job.endswith(("-packages", "-2")))),
        "core-first", *FIRST, "core-library", *SMALL, "core-formulas", "core-faults",
        "core-shared", "core-ether", "core-docs", "core-backend", "core-chain", "core-corpus", "spec-properties", "spec-upgrades")


# scripts/core.py and scripts/core_property.py start only with a compiled engine. Without the library of its tactics they
# would interpret them, which takes several times longer.
ENGINE = *PY, "scripts/core_native.py"


# Each suite is one CI job. It passes from an empty Lake cache. The workflow has one job that provides the engine for all of them.
SUITES = {
    **{name: [ENGINE, (*PY, "untrusted/core_suite.py", "--milestone", *which)] for name, which in {**MADE, **CORE}.items()},
    # The unaltered contracts of all ready milestones. This is the first answer whether a merge broke one of them. The paths
    # of a long contract are divided, since they would take longer than all the others together.
    "core-first": [ENGINE, (*PY, "untrusted/core_suite.py", "--first", "--jobs", "2")],
    **{name: [ENGINE, (*PY, "untrusted/core_suite.py", "--first", "--part", f"{k}/{len(FIRST)}", "--without", "three-pool")] for k, name in enumerate(FIRST, 1)},
    "core-gas": [
        ENGINE,
        (*PY, "untrusted/core_suite.py", "--milestone", "gas"),
        TOOLS,
        (*PY, "bench/core_packages.py", "--build", "--check-gas", "--packages", "dist/packages/uniswap-v1", "--packages", "dist/packages/three-pool"),
    ],
    # The Lean modules, the solvers, the EVM model and the programs that compare results.
    "core-library": [
        ENGINE,
        ANVIL,
        (*PY, "scripts/test_core_library.py"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreMath.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreArith.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSolver.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSeal.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreAbi.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreArity.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreShared.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreStatement.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreFollow.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreAlike.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSelector.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreLength.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreChosen.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSearch.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSums.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreFunding.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreTotals.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreKeys.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreRowKeys.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreTheory.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreAuto.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreCurve.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreTogether.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreCommon.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreNested.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreShare.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreCalls.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreOwed.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSure.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreConserved.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreWithin.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreTimes.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreBalances.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreCovered.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreRow.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CorePoolCovered.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSolvent.lean"),
        (*PY, "scripts/test_core_math.py"),
        (*PY, "scripts/test_core_native.py"),
        (*PY, "scripts/test_core_solver.py"),
        (*PY, "scripts/test_core_names.py"),
        (*PY, "scripts/test_core_lift.py"),
        (*PY, "scripts/test_core_proxies.py"),
        (*PY, "scripts/test_core_behind.py"),
        (*PY, "scripts/test_core_import.py"),
        (*PY, "scripts/test_core_command.py"),
        (*PY, "scripts/test_core_theorem.py"),
        (*PY, "scripts/test_core_vault_order.py"),
        (*PY, "tests/core/refute/test_refute.py"),
        (*PY, "tests/core/theorems/test_kept.py"),
        (*PY, "tests/core/order/test_order.py"),
        (*PY, "tests/core/machine/test_model.py"),
        (*PY, "scripts/test_core_instructions.py"),
        (*PY, "scripts/test_core_mutants.py"),
        # The programs that count, each with a planted loss that it has to notice.
        (*PY, "scripts/test_core_counts.py"),
        (*PY, "untrusted/core_mutants.py", "examples/auto/Allocation.hence"),
        (*PY, "untrusted/core_mutants.py", "tests/core/small/Season.hence", "--joins"),
        (*PY, "untrusted/core_mutants.py", "tests/core/callees/Desk.hence", "--callee", "tests/core/callees/Rates.hence"),
        (*PY, "untrusted/core_mutants.py", "tests/core/small/Titles.hence", "--creation"),
        TOOLS,
        (*PY, "untrusted/test_core_round.py", "--anvil"),
        (*PY, "bench/test_core_packages.py"),
    ],
    # The smallest contracts that show one step of the engine. There are hundreds, so two jobs share them.
    # The search has its own budget. This limit only ends a hang, also on a slow machine. RipeClub took 626 s on four processors
    # of ours, with two others beside it.
    **{name: [ENGINE, (*PY, "untrusted/core_small.py", "--seconds", "3600", "--jobs", "3", "--part", f"{k}/{len(SMALL)}")] for k, name in enumerate(SMALL, 1)},
    # Fees, shares, interest and other formulas of most contracts, as an author writes them, and what a report says.
    "core-formulas": [
        ENGINE,
        ANVIL,
        (*PY, "untrusted/core_small.py", "--folder", "tests/core/formulas", "--seconds", "3600", "--jobs", "3"),
        (*PY, "scripts/test_core_trust.py"),
        (*PY, "scripts/test_core_planted.py"),
        (*PY, "scripts/test_core_computed.py"),
        (*PY, "scripts/test_core_unobserved.py"),
        (*PY, "scripts/test_core_hidden.py"),
        (*PY, "scripts/test_core_confined.py"),
        (*PY, "scripts/test_core_shown.py"),
        (*PY, "scripts/test_core_placement.py"),
        (*PY, "scripts/test_core_size.py"),
        (*PY, "scripts/test_core_link.py"),
        (*PY, "scripts/test_core_pieces.py"),
        (*PY, "scripts/test_core_refusals.py"),
        (*PY, "scripts/test_core_open.py"),
        (*PY, "scripts/test_core_apart.py"),
        (*PY, "scripts/test_core_unlocked.py"),
    ],
    # Packages with a wrong statement, price, key or hint, which must be rejected.
    "core-faults": [
        ENGINE,
        ANVIL,
        (*PY, "scripts/test_core_clock.py"),
        (*PY, "scripts/test_core_outside.py"),
        (*PY, "scripts/test_core_lengths.py"),
        (*PY, "scripts/test_core_takeover.py"),
        (*PY, "scripts/test_core_creation.py"),
        (*PY, "scripts/test_core_engraved.py"),
        (*PY, "scripts/test_core_hints.py"),
        (*PY, "scripts/test_core_layout_hints.py"),
        (*PY, "scripts/test_core_text.py"),
        (*PY, "scripts/test_core_strings.py"),
        (*PY, "scripts/test_core_joins.py"),
        (*PY, "scripts/test_core_kept.py"),
        (*PY, "scripts/test_core_invalid.py"),
        (*PY, "scripts/test_core_endless.py"),
        (*PY, "scripts/test_core_malicious.py"),
        (*PY, "scripts/test_core_keys.py"),
        (*PY, "scripts/test_core_layouts.py"),
        (*PY, "scripts/test_core_short.py"),
        (*PY, "scripts/test_core_callees.py"),
        (*PY, "scripts/test_core_little.py"),
        (*PY, "scripts/test_core_balance.py"),
        (*PY, "scripts/test_core_division.py"),
        (*PY, "scripts/test_core_decodes.py"),
        (*PY, "scripts/test_core_echo.py"),
        (*PY, "scripts/test_core_gone.py"),
        (*PY, "scripts/test_core_steady.py"),
    ],
    "core-shared": [ENGINE, (*PY, "scripts/test_core_shared.py")],
    # What a source promises about its own ether, with wrong bytecode and wrong sources that must not verify.
    "core-ether": [ENGINE, (*PY, "tests/core/ether/test_ether.py")],
    # Two builds of a source give the same bytes. All sources take more than four processor hours, so a push does not wait for it.
    "core-repeat": [ENGINE, (*PY, "scripts/test_core_repeat.py")],
    # Every example in the documentation, read and compiled, and every message and command that it explains. The proofs and the
    # commands on the pages take eleven minutes, so a push does not wait for them.
    "core-docs": [ENGINE, (*PY, "scripts/test_core_docs.py"), (*PY, "scripts/test_core_gas_page.py"), (*PY, "scripts/test_core_messages.py"),
                  (*PY, "scripts/test_core_cli.py")],
    "core-docs-proofs": [ENGINE, CAST, (*PY, "scripts/test_core_docs.py", "--prove", "--proofs", "2")],
    # The example calls of every contract, on Anvil with the promised gas and in the interpreter of specifications.
    "core-chain": [ENGINE, ANVIL, (*PY, "untrusted/test_core_altered.py"), (*PY, "scripts/test_core_examples.py", "--jobs", "4"),
                   (*PY, "scripts/test_core_forks.py")],
    # The specifications that the engine proves unaided. A source that gets less far than tests/core/corpus.json says is a loss.
    "core-corpus": [
        ENGINE,
        (*PY, "scripts/test_core_corpus.py"),
        # Pool took 281 s alone on four processors of ours, and a stored proof without an answer fails the job. This limit only ends a hang.
        (*PY, "scripts/core_corpus.py", "--jobs", "2", "--seconds", "1200"),
    ],
    # Contracts written from the guide alone. Each has to do what is stored, also those that do not verify yet. These can use
    # their whole time limit, so a push does not run them. The longest that verifies, BasketSwap, took 15 minutes with four
    # threads of our machine, and here each source has two. A verified one that runs out of time fails the job.
    **{f"core-unseen-{k}": [ENGINE, (*PY, "untrusted/core_unseen.py", "--jobs", "2", "--seconds", "5400", "--part", f"{k}/2")] for k in (1, 2)},
    "spec-properties": [
        ENGINE,
        (*PY, "tests/core/spec/test_properties.py"),
        (*PY, "tests/core/spec/test_claims.py", "--stored"),
    ],
    # Every invariant of the examples as a property. This takes long, so a push does not run it.
    "spec-claims": [ENGINE, (*PY, "tests/core/spec/test_claims.py")],
    # Which reasons to revert a report of the whole 3pool lists. This needs only the source, so it says that a proof got lost
    # also while the contract does not verify. It takes long, so a push does not run it.
    "core-reasons": [ENGINE, (*PY, "untrusted/core_reasons.py", "examples/core/ThreePool.hence", "--clock", "64")],
    "spec-upgrades": [ENGINE, (*PY, "tests/core/spec/test_upgrades.py")],
    # The compiler of the Core engine is not trusted. These runs find its mistakes before the checker does.
    "core-backend": [
        ANVIL,
        ("lake", "build", "Hence.Core.Spec.Export", "Hence.Core.Spec.Import", "Hence.Core.Spec.Reverts", "Hence.Core.Spec.Replay"),
        (*PY, "tests/core/spec/test_spec.py"),
        (*PY, "tests/core/spec/test_grammar.py"),
        (*PY, "tests/core/spec/test_guide.py"),
        (*PY, "tests/core/spec/test_reference.py"),
        (*PY, "tests/core/spec/test_language.py"),
        (*PY, "tests/core/spec/test_pools.py"),
        (*PY, "tests/core/spec/test_replay.py"),
        (*PY, "untrusted/core_cases.py", "--doubt", "5"),
        (*PY, "untrusted/core_reasons.py"),
        # The first job runs this too, but it has no Lean.
        (*PY, "untrusted/test_core_suite.py", "--lean"),
        (*PY, "scripts/test_core_token.py"),
        (*PY, "scripts/test_core_stock.py"),
        (*PY, "scripts/test_core_random.py"),
        (*PY, "scripts/test_core_meaning.py"),
        (*PY, "scripts/test_core_pool.py"),
        (*PY, "scripts/test_core_runs.py"),
        # A method that needs more gas than before is still proved, so only the stored numbers show it.
        (*PY, "scripts/core_prices.py"),
        (*PY, "scripts/test_core_upgrade.py"),
    ],
    # What npm writes depends on the zlib in its Node, so repack.py gives the archive the same bytes everywhere.
    # The test of the installed archive needs only some of its files, so all of them are compared first.
    "archive": [(*PY, "npm/repack.py", "--bundle"), (*PY, "untrusted/test_archive.py"), ("npm", "test", "--", "--packed")],
    # Two projects as an independent author would send them, with the installed archive and with a wrong expected result.
    "round": [ANVIL, (*PY, "untrusted/core_round.py", "rehearse")],
}


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def checkout():
    def git(*args):
        return subprocess.check_output(["git", *args], text=True, cwd=ROOT).strip()
    return dict(commit=git("rev-parse", "HEAD"), dirty=bool(git("status", "--porcelain")))


def run(suite, commands, out, archive=None, expected=None):
    out.mkdir(parents=True, exist_ok=True)
    report = dict(suite=suite, source=checkout(), status="running",
                  stages=[dict(command=list(args), status="pending") for args in commands])
    if expected is not None:
        report["archive"] = expected

    def save():
        target = out / f"{suite}.json"
        tmp = target.with_suffix(".tmp")
        tmp.write_text(json.dumps(report, indent=2) + "\n")
        tmp.replace(target)

    env = os.environ.copy()
    if any(step in ANVIL_INSTALLERS for step in commands):
        env["PATH"] = str(ROOT / ".work/bench") + os.pathsep + env["PATH"]
    for i, row in enumerate(report["stages"]):
        log = out / f"{suite}-{i}.log"
        row.update(status="running", log=log.name)
        save()
        print("+", shlex.join(row["command"]), flush=True)
        start = time.monotonic()
        try:
            with log.open("wb") as stream, subprocess.Popen(
                    row["command"], cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
                for line in proc.stdout:
                    stream.write(line)
                    sys.stdout.buffer.write(line)
                    sys.stdout.buffer.flush()
            row.update(exit=proc.returncode, sha256=digest(log))
            if proc.returncode:
                raise SystemExit(proc.returncode)
            if archive is not None:
                current = dict(name=archive.name, sha256=digest(archive))
                if report.setdefault("archive", current) != current:
                    raise SystemExit("Archive changed during installation test")
        except BaseException as error:
            row.update(status="failed", error=str(error))
            report.update(status="failed")
            raise
        else:
            row.update(status="passed")
        finally:
            row.update(seconds=round(time.monotonic() - start, 3))
            save()
    report["end"] = checkout()
    if report["source"] != report["end"]:
        report.update(status="source changed")
        save()
        raise SystemExit("Checkout changed during tests")
    report.update(status="passed")
    save()


def archive_name():
    version = json.loads((ROOT / "package.json").read_text())["version"]
    return f"hence-lang-cli-{version}.tgz"


def validate(path, current):
    suite = path.stem
    if current["dirty"] or suite not in SUITES or path.suffix != ".json":
        raise ValueError("expected a known check on a clean checkout")
    data = json.loads(path.read_text())
    if (not isinstance(data, dict) or data.get("suite") != suite or data.get("status") != "passed"
            or data.get("source") != current or data.get("end") != current):
        raise ValueError(f"{path} did not pass on the current clean revision")
    rows = data.get("stages")
    if not isinstance(rows, list) or len(rows) != len(SUITES[suite]):
        raise ValueError(f"{path} has an incomplete stage list")
    for i, (row, command) in enumerate(zip(rows, SUITES[suite])):
        log = path.with_name(f"{suite}-{i}.log")
        if (not isinstance(row, dict) or row.get("status") != "passed" or row.get("exit") != 0
                or row.get("log") != log.name or row.get("sha256") != digest(log)):
            raise ValueError(f"{log} is missing, failed or changed")
        # Python lives at different absolute paths on different runners.
        actual = row.get("command")
        if (command[:2] == PY and isinstance(actual, list) and actual and
                isinstance(actual[0], str) and Path(actual[0]).name.startswith("python")):
            actual = [sys.executable, *actual[1:]]
        if actual != list(command):
            raise ValueError(f"{path} stage {i} command changed")
    if suite in INSTALLED or suite == "archive":
        archive = path.parent.parent / archive_name()
        if data.get("archive") != dict(name=archive.name, sha256=digest(archive)):
            raise ValueError(f"{path} archive digest mismatch")
        return data["archive"]


def together(paths):
    """The parts of a milestone have divided one list of checks about the same packages, and nothing of it is missing."""
    def said(suite, line):
        found = re.findall(line, paths[suite].with_name(f"{suite}-{len(SUITES[suite]) - 1}.log").read_text(), re.M)
        if len(found) != 1:
            raise ValueError(f"{suite} does not say what it did")
        return found[0]

    for name, n in PARTS.items():
        packages = said(f"core-{name}-packages", rf"^Packages of {name}: \d+ built and verified, digest ([0-9a-f]{{16}})\.")
        lists, ran = set(), 0
        for k in range(1, n + 1):
            did, *whole, used = said(f"core-{name}-{k}", rf"^Part {k}/{n} of {name}: (\d+) of (\d+) checks succeeded, "
                                                         r"list ([0-9a-f]{16})\. Packages ([0-9a-f]{16})\.")
            if did == "0":
                raise ValueError(f"part {k} of {name} has nothing to check, so PARTS is too large")
            if used != packages:
                raise ValueError(f"part {k} of {name} checked other packages")
            lists.add(tuple(whole))
            ran += int(did)
        if len(lists) != 1 or ran != int(min(lists)[0]):
            raise ValueError(f"the parts of {name} do not make up one list of checks")
        for workload in MEASURED.get(name, ()):
            used = said("core-gas", rf"^Measured {workload} from packages ([0-9a-f]{{16}})\.$")
            if used != packages:
                raise ValueError(f"core-gas measured {workload} from other packages")


def reconcile(paths, current):
    paths, reports = list(paths), {}
    archive = None
    for path in paths:
        if path.stem in reports:
            raise ValueError(f"duplicate check for {path.stem}")
        package = validate(path, current)
        if package is not None:
            if archive is not None and package != archive:
                raise ValueError("checks used different npm archives")
            archive = package
        reports[path.stem] = digest(path)
    missing = SUITES.keys() - reports.keys()
    if missing:
        raise ValueError("missing checks for " + ", ".join(sorted(missing)))
    together({path.stem: path for path in paths})
    return dict(source=current, archive=archive, report_sha256=reports)


def jobs(candidate=False, nightly=False):
    """Matrices for the workflow. The archive has its own job, which the installed checks wait for. A nightly run has all
    suites of a release candidate but those of the milestones that are not ready, which would only fail, and of RELEASE."""
    checks = [s for s in SUITES if s not in INSTALLED and s != "archive"] if candidate or nightly else PUSH
    if nightly:
        names = {s: name for s, (name, *_) in (MADE | CORE).items()}
        checks = [s for s in checks if s not in names or READY[names[s]] and names[s] not in RELEASE]
    parts = [s for s in checks if s in WAIT]
    return dict(packages=[s for s in checks if s in MADE], parts=parts, checks=[s for s in checks if s not in MADE and s not in parts], installed=[s for s in SUITES if s in INSTALLED] if candidate or nightly else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=[*SUITES, "summary", "jobs"])
    parser.add_argument("reports", type=Path, nargs="*", help="explicit suite JSON files for summary")
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--candidate", action="store_true", help="with jobs, list every suite of a release candidate")
    kind.add_argument("--nightly", action="store_true", help="with jobs, leave out the milestones that are not ready")
    args = parser.parse_args()
    if (args.candidate or args.nightly) and args.suite != "jobs":
        parser.error("only jobs accepts --candidate and --nightly")
    if args.suite == "jobs":
        print("\n".join(f"{name}={json.dumps(suites)}" for name, suites in jobs(args.candidate, args.nightly).items()))
        return
    if not __debug__:
        parser.error("test assertions must be enabled")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    out = ROOT / "dist/checks"
    archive = expected = None
    try:
        if args.suite == "summary":
            paths = args.reports or [out / f"{suite}.json" for suite in SUITES]
            print(json.dumps(reconcile(paths, checkout()), indent=2, sort_keys=True))
            return
        if args.reports:
            parser.error("only summary accepts reports")
        if args.suite in INSTALLED or args.suite == "archive":
            archive = ROOT / "dist" / archive_name()
        if args.suite in INSTALLED:
            expected = validate(out / "archive.json", checkout())
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.suite.startswith(("core-", "spec-")):
        # Also for the files that Lean reads without a Python program in between.
        core_solvers.find()
    run(args.suite, SUITES[args.suite], out, archive, expected)


if __name__ == "__main__":
    main()
