"""Run one GitHub Actions job locally. Reports are test evidence, never proof inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PY = (sys.executable, "-Bu")
SUITES = {
    "compiler": [
        (*PY, "scripts/compiler_regressions.py"),
        (*PY, "scripts/check_alpha_closure.py"),
        (*PY, "scripts/beta_pools.py"),
    ],
    "engine": [(*PY, "scripts/engine_suite.py")],
    "cancun": [
        (*PY, "bench/toolchain.py", "--only", "anvil"),
        (*PY, "scripts/test_auto_gas_evm.py"),
        (*PY, "scripts/test_auto_constructor_evm.py"),
        (*PY, "scripts/test_partial_arithmetic.py", "--anvil"),
        (*PY, "scripts/test_source_book.py"),
        (*PY, "scripts/test_book_history.py", "--linked"),
    ],
    "archive": [("npm", "run", "bundle"), ("npm", "test", "--", "--packed")],
    "protocols": [("npm", "test", "--", "--protocols")],
}


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def checkout():
    def git(*args):
        return subprocess.check_output(["git", *args], text=True, cwd=ROOT).strip()
    return dict(commit=git("rev-parse", "HEAD"), dirty=bool(git("status", "--porcelain")))


def run(suite, commands, out, archive=None):
    out.mkdir(parents=True, exist_ok=True)
    report = dict(suite=suite, source=checkout(), status="running",
                  stages=[dict(command=list(args), status="pending") for args in commands])

    def save():
        target = out / f"{suite}.json"
        tmp = target.with_suffix(".tmp")
        tmp.write_text(json.dumps(report, indent=2) + "\n")
        tmp.replace(target)

    env = os.environ.copy()
    if suite == "cancun":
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


def reviewed_archive(archive, report, current):
    try:
        prior = json.loads(report.read_text())
        return (not current["dirty"] and prior.get("suite") == "archive" and
                prior.get("status") == "passed" and prior.get("source") == prior.get("end") == current and
                prior.get("archive") == dict(name=archive.name, sha256=digest(archive)))
    except (OSError, ValueError, AttributeError):
        return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=SUITES)
    args = parser.parse_args()
    if not __debug__:
        parser.error("test assertions must be enabled")
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ.setdefault("HENCE_REPLAY_THREADS", "2")
    os.environ.setdefault("LEAN_WORKERS", "2")
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    archive = None
    if args.suite in {"archive", "protocols"}:
        version = json.loads((ROOT / "package.json").read_text())["version"]
        archive = ROOT / f"dist/hence-lang-cli-{version}.tgz"
    if args.suite == "protocols" and not reviewed_archive(archive, ROOT / "dist/checks/archive.json", checkout()):
        parser.error("Run the archive suite on this clean revision before testing protocols")
    run(args.suite, SUITES[args.suite], ROOT / "dist/checks", archive)


if __name__ == "__main__":
    main()
