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
ANVIL = (*PY, "bench/toolchain.py", "--only", "anvil")
# GitHub ends a job after six hours. These milestones have several jobs. Each does the first check of a case and its share
# of the controls, and `summary` accepts them only together. The numbers are a guess until each has run on GitHub.
PARTS = {"slice": 4, "three-pool": 8, "uniswap-v1": 8}
# At least one job for each Core milestone, so a new one cannot be left out. Each fails until its milestone is ready and passes.
READY = {row["id"]: row["ready"] for row in json.loads((ROOT / "tests/core/milestones.json").read_text())["milestones"]}
CORE = {f"core-{name}" + (f"-{k}" if name in PARTS else ""): (name, *(("--part", f"{k}/{PARTS[name]}") if name in PARTS else ()))
        for name in READY for k in range(1, PARTS.get(name, 1) + 1)}
INSTALLED = {"protocols", "holdouts", "holdouts-third", "properties"}
# Every push runs these and the ready Core milestones, of a long one only a part. A release candidate runs all suites.
PUSH = (*(job for job, (name, *part) in CORE.items() if READY[name] and (not part or job.endswith("-1"))), "core-library", "core-backend", "core-examples", "core-corpus", "spec-properties",
        "spec-upgrades", "compiler", "linked", "engine", "cancun", "cancun-market", "cancun-programs")


# scripts/core.py and scripts/core_property.py start only with a compiled engine. Without the library of its tactics they
# would interpret them, which takes several times longer.
ENGINE = *PY, "scripts/core_native.py"


MIGRATED = [str(p.relative_to(ROOT)) for p in sorted((ROOT / "examples/core/migrated").rglob("*.hence"))]


def stable(name, *cases):
    """Prove, replay and execute some of the eight Stable variants in their own cache."""
    return [ANVIL, (*PY, "scripts/beta_pools.py", "--full", "--out", f".work/beta-full/{name}", "--only", *cases)]


# Each suite is one CI job and must pass from an empty Lake cache.
SUITES = {
    **{name: [ENGINE, (*PY, "untrusted/core_suite.py", "--milestone", *which)] for name, which in CORE.items()},
    "core-gas": [
        ENGINE,
        (*PY, "untrusted/core_suite.py", "--milestone", "gas"),
        (*PY, "bench/toolchain.py"),
        (*PY, "bench/core_packages.py", "--build"),
    ],
    # Finished parts of the Core engine that do not need its driver.
    "core-library": [
        ANVIL,
        (*PY, "scripts/test_core_library.py"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreMath.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreArith.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSolver.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSeal.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreAbi.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreShared.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreFollow.lean"),
        ("lake", "env", "lean", "-DwarningAsError=true", "tests/CoreSearch.lean"),
        (*PY, "scripts/test_core_math.py"),
        ENGINE,
        # The search has its own budget. This limit only ends a hang, also on a slow machine.
        (*PY, "untrusted/core_small.py", "--seconds", "1200", "--jobs", "3"),
        (*PY, "scripts/test_core_native.py"),
        (*PY, "tests/core/order/test_order.py"),
        (*PY, "scripts/test_core_command.py"),
        (*PY, "scripts/test_core_trust.py"),
        (*PY, "scripts/test_core_computed.py"),
        (*PY, "scripts/test_core_hidden.py"),
        (*PY, "scripts/test_core_clock.py"),
        (*PY, "scripts/test_core_lengths.py"),
        (*PY, "scripts/test_core_takeover.py"),
        (*PY, "scripts/test_core_creation.py"),
        (*PY, "scripts/test_core_solver.py"),
        (*PY, "scripts/test_core_hints.py"),
        (*PY, "scripts/test_core_text.py"),
        (*PY, "scripts/test_core_strings.py"),
        (*PY, "scripts/test_core_joins.py"),
        (*PY, "scripts/test_core_keys.py"),
        (*PY, "scripts/test_core_short.py"),
        (*PY, "scripts/test_core_callees.py"),
        (*PY, "scripts/test_core_shown.py"),
        (*PY, "scripts/test_core_placement.py"),
        (*PY, "tests/core/machine/test_model.py"),
        (*PY, "scripts/test_core_balance.py"),
        (*PY, "scripts/test_core_division.py"),
        (*PY, "scripts/test_core_names.py"),
        (*PY, "scripts/test_core_mutants.py"),
        (*PY, "untrusted/core_mutants.py", "examples/auto/Allocation.hence"),
        (*PY, "untrusted/core_mutants.py", "tests/core/small/Season.hence", "--joins"),
        (*PY, "untrusted/core_mutants.py", "tests/core/callees/Desk.hence", "--callee", "tests/core/callees/Rates.hence"),
        (*PY, "untrusted/core_mutants.py", "tests/core/small/Titles.hence", "--creation"),
        (*PY, "bench/toolchain.py"),
        (*PY, "untrusted/test_core_round.py", "--anvil"),
        (*PY, "bench/test_core_packages.py"),
    ],
    # The example calls of every contract, on Anvil with the promised gas and in the interpreter of specifications.
    "core-examples": [ENGINE, ANVIL, (*PY, "scripts/test_core_examples.py", "--jobs", "4")],
    # How many specifications the engine proves unaided. A report without a threshold: it fails only if it cannot run.
    "core-corpus": [
        ENGINE,
        (*PY, "scripts/core_corpus.py", "--jobs", "2", "--seconds", "300"),
        (*PY, "scripts/core_corpus.py", "--jobs", "2", "--seconds", "300", *MIGRATED),
    ],
    "spec-properties": [
        ENGINE,
        (*PY, "tests/core/spec/test_properties.py"),
        (*PY, "tests/core/spec/test_claims.py", "--stored"),
    ],
    # Every invariant of the examples as a property. This takes long, so a push does not run it.
    "spec-claims": [ENGINE, (*PY, "tests/core/spec/test_claims.py")],
    "spec-upgrades": [ENGINE, (*PY, "tests/core/spec/test_upgrades.py")],
    # The compiler of the Core engine is not trusted. These runs find its mistakes before the checker does.
    "core-backend": [
        ANVIL,
        ("lake", "build", "Hence.Core.Spec.Export", "Hence.Core.Spec.Import", "Hence.Core.Spec.Reverts", "Hence.Core.Spec.Replay"),
        (*PY, "tests/core/spec/test_spec.py"),
        (*PY, "tests/core/spec/test_grammar.py"),
        (*PY, "tests/core/spec/test_pools.py"),
        (*PY, "tests/core/spec/test_replay.py"),
        (*PY, "tests/core/spec/test_migrate.py"),
        (*PY, "untrusted/core_cases.py"),
        (*PY, "scripts/test_core_token.py"),
        (*PY, "scripts/test_core_stock.py"),
        (*PY, "scripts/test_core_random.py"),
        (*PY, "scripts/test_core_pool.py"),
        (*PY, "scripts/test_core_runs.py"),
        (*PY, "scripts/test_core_upgrade.py"),
    ],
    "compiler": [
        (*PY, "scripts/compiler_regressions.py"),
        (*PY, "scripts/check_alpha_closure.py"),
        (*PY, "scripts/beta_pools.py"),
        (*PY, "untrusted/replay_alpha.py", "--compat"),
    ],
    # Keep the linked checks separate from the quick compiler pass. Each
    # command requires its own exit status and log, including each journal.
    "linked": [
        (*PY, "scripts/test_storage_suffix.py"),
        (*PY, "scripts/test_storage_paths.py", "--recheck"),
        (*PY, "scripts/test_bounded_upgrade.py"),
        (*PY, "scripts/test_market_route_orders.py"),
        (*PY, "scripts/test_service_network.py"),
        (*PY, "scripts/test_protocol_cover.py", "--linked", "--engine", "market"),
        (*PY, "scripts/test_protocol_cover.py", "--linked", "--engine", "three-pool-linked"),
        # Reuse the stock build in a private workspace for the changed 40-method pool.
        (*PY, "scripts/test_three_pool_rebuild.py", "--rename", "--reverse", "--extend",
         "--native-images", "--recheck"),
    ],
    "engine": [(*PY, "scripts/engine_suite.py")],
    "cancun": [
        ANVIL,
        (*PY, "bench/v1_market_history.py", "--check"),
        (*PY, "bench/three_pool_history.py", "--access-list", "--check"),
        (*PY, "scripts/test_three_pool_gas.py"),
        (*PY, "scripts/test_three_pool_budget.py"),
        (*PY, "scripts/test_auto_gas_evm.py"),
        (*PY, "scripts/test_auto_constructor_evm.py"),
        (*PY, "scripts/test_proxy_runtime.py", "--anvil"),
        (*PY, "scripts/test_static_deployment.py", "--anvil", "--linked"),
        (*PY, "scripts/test_static_deployment.py", "--anvil", "--readers"),
        (*PY, "scripts/test_static_deployment.py", "--anvil", "--funded"),
    ],
    "cancun-market": [
        ANVIL,
        (*PY, "scripts/test_factory_start.py"),
        (*PY, "scripts/test_factory_series.py"),
        (*PY, "scripts/test_market_factory_history.py"),
        (*PY, "scripts/test_market_next_probe.py"),
        (*PY, "scripts/test_market_input_limit.py", "--anvil"),
        # Replay one specialized package with both sale guards changed.
        (*PY, "scripts/test_market_sale_limit.py", "--anvil", "--model"),
    ],
    "cancun-programs": [
        ANVIL,
        (*PY, "scripts/test_partial_arithmetic.py", "--anvil"),
        (*PY, "scripts/test_source_book.py"),
        (*PY, "scripts/test_book_history.py", "--linked"),
        (*PY, "scripts/test_affine_chain.py", "--linked", "--gas"),
        (*PY, "scripts/test_auto_share_ledger.py", "--linked", "--gas"),
        (*PY, "scripts/test_placement.py", "--wide", "--anvil"),
        (*PY, "scripts/test_flash_source.py"),
        (*PY, "scripts/test_land_flash.py", "--full", "--anvil"),
        (*PY, "bench/toolchain.py", "--only", "solc"),
        (*PY, "scripts/test_publication.py", "--anvil"),
    ],
    "archive": [("npm", "run", "bundle"), ("npm", "test", "--", "--packed"), ("npm", "test", "--", "--core")],
    "protocols": [("npm", "test", "--", "--protocols")],
    "holdouts": [ANVIL, ("bash", "npm/holdouts.sh")],
    "holdouts-third": [ANVIL, ("bash", "npm/holdouts.sh", "--third")],
    # Independent evidence for every pair, sharing the installed engine's Lake cache.
    "properties": [
        (*PY, "untrusted/property_pairs.py", "--only", case)
        for case in ("supply", "vault", "stable")
    ],
    "stable-baseline": stable("baseline", "baseline", "local"),
    "stable-view": stable("view", "view", "entity"),
    "stable-fees": stable("fees", "fee", "admin"),
    "stable-curve": stable("curve", "curve", "combined"),
    "gas": [
        (*PY, "website/gas.py", "--qualify"),
        (*PY, "bench/test_beta_performance.py"),
        (*PY, "bench/toolchain.py"),
        (*PY, "bench/beta_performance.py", ".work/beta-gas"),
    ],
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
    if ANVIL in commands:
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
    """The parts of a milestone have divided one list of checks, and nothing of it is missing."""
    for name, n in PARTS.items():
        lists, ran = set(), 0
        for k in range(1, n + 1):
            suite = f"core-{name}-{k}"
            text = paths[suite].with_name(f"{suite}-{len(SUITES[suite]) - 1}.log").read_text()
            found = re.findall(rf"^Part {k}/{n} of {name}: (\d+) of (\d+) checks succeeded, list ([0-9a-f]{{16}})\.", text, re.M)
            if len(found) != 1:
                raise ValueError(f"{suite} does not say which checks it ran")
            lists.add(found[0][1:])
            ran += int(found[0][0])
        if len(lists) != 1 or ran != int(min(lists)[0]):
            raise ValueError(f"the parts of {name} do not make up one list of checks")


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


def jobs(candidate):
    """Matrices for the workflow. The archive has its own job, which the installed checks wait for."""
    checks = [s for s in SUITES if s not in INSTALLED and s != "archive"] if candidate else PUSH
    return dict(checks=list(checks), installed=[s for s in SUITES if s in INSTALLED] if candidate else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=[*SUITES, "summary", "jobs"])
    parser.add_argument("reports", type=Path, nargs="*", help="explicit suite JSON files for summary")
    parser.add_argument("--candidate", action="store_true", help="with jobs, list every suite of a release candidate")
    args = parser.parse_args()
    if args.candidate and args.suite != "jobs":
        parser.error("only jobs accepts --candidate")
    if args.suite == "jobs":
        print("\n".join(f"{name}={json.dumps(suites)}" for name, suites in jobs(args.candidate).items()))
        return
    if not __debug__:
        parser.error("test assertions must be enabled")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ.setdefault("HENCE_REPLAY_THREADS", "2")
    os.environ.setdefault("LEAN_WORKERS", "2")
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
