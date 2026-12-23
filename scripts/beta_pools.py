"""Measure the Stable edits in design/legacy-evidence.md. By default only parse and preflight.

python3 -B scripts/beta_pools.py --full --only baseline fee
python3 -B scripts/beta_pools.py --replay --only fee

Each requested stage must pass for every selected case. A nonzero exit can
therefore be expected on a partially supported compiler. JSON goes to stdout
and OUT/report.json. Stage logs and reusable packages live under OUT/<case>.
In --full mode each successful proof is followed immediately by that
package's independent replay. Stage times sum the individual runs.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

import pool_project
import release

ROOT = release.ROOT
SOURCE = ROOT / "examples/pools/projects/FullStable.hence"
SHARES = "external view totalShares() = shares"
EDITS = {
    "local": [("scale", "unitScale", 10)],
    "entity": [("Coin", "Asset", 10)],
    "view": [(SHARES, SHARES + "\n  external view providerAddress() = provider", 1)],
    "fee": [("fee * 2500", "fee * 2000", 1)],
    "admin": [("unitOut * 2", "unitOut * 3", 1)],
    "curve": [("5999*d*w", "2999*d*w", 1), ("6000*(", "3000*(", 1)],
}
CASES = ("baseline", *EDITS, "combined")
STAGES = ("parse", "preflight", "build", "proof", "replay", "execution")


def approved(case, source):
    edits = EDITS if case == "combined" else [] if case == "baseline" else [case]
    for edit in edits:
        for before, after, count in EDITS[edit]:
            if source.count(before) != count:
                raise ValueError(f"review the {edit} edit after changes to FullStable.hence")
            source = source.replace(before, after)
    return source.encode()


def command(folder, stage, script, *args):
    cmd = [sys.executable, "-B", "-u", f"scripts/{script}.py", *map(str, args)]
    proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    (folder / f"{stage}.log").write_text(proc.stdout + proc.stderr)
    if proc.returncode:
        raise ValueError((proc.stderr or proc.stdout or f"exit {proc.returncode}")[-1500:].strip())
    return proc.stdout


def preflight(stage, rows, sources, out, plan):
    if stage == "parse":
        # All edits preserve the deployment block. Use its actual CREATE addresses.
        deploy = next(iter(sources.values())).partition(b"}")[0] + b"}"
        plan = pool_project.resolve(deploy)
        pool_project.lp.run(ROOT, "build", "Hence.DSL.PoolSource")
        output = pool_project.lp.run(
            ROOT, "env", "lean", "--run", "scripts/BetaPoolParse.lean",
            *map(str, plan.addresses), *(str(out / case / "approved.hence") for case in rows))
        lines = output.splitlines()
    else:
        lines = pool_project.check_contracts(plan, [sources[case] for case in rows])
    if len(lines) != len(rows):
        raise ValueError(f"expected {len(rows)} responses, received {len(lines)}")
    for row, line in zip(rows.values(), lines):
        status = "passed" if line == "ok" or line.startswith("ok ") else "failed"
        row[stage] = dict(status=status, message=line)
    return plan


def evaluate(stage, case, folder, source, row):
    request = folder / "approved.hence"
    target = folder / "package"
    if request.read_bytes() != source:
        raise ValueError("approved source changed during run")
    if stage == "build":
        # Explain assembles all six images. The next step checks them.
        preview = json.loads(command(folder, stage, "hence", "explain", request))
        if preview["profile"] != "Stable" or preview["project_sha256"] != release.sha(source):
            raise ValueError("preview does not match the approved Stable source")
        return preview
    if stage == "proof":
        # Build checks the proof even if the package already exists.
        command(folder, stage, "hence", "build", request, target)
    files = release.linked_package(target)
    if files["project.hence"] != source:
        raise ValueError("package differs from approved source")
    digest = release.linked_evidence(case, files).split()[-1]
    if stage == "proof":
        plan = row["build"]["result"]
        for name, expected in plan["sha256"].items():
            image = bytes.fromhex(files[name + ".hex"].decode().strip().removeprefix("0x"))
            if release.sha(image) != expected:
                raise ValueError(f"{name} differs from preview")
        return dict(tree_sha256=digest)
    # Exercise cross-directory replay. Older packages still need a sibling
    # snapshot because they recorded a relative path to the producer.
    previous = row["proof"] if stage == "replay" else row["replay"]
    if previous["status"] == "passed" and previous["result"]["tree_sha256"] != digest:
        raise ValueError("package changed between stages")
    with TemporaryDirectory(dir=folder) as temp:
        snapshot = Path(temp)
        if files["lakefile.toml"].endswith(pool_project.PORTABLE):
            snapshot /= "relocated"
            snapshot.mkdir()
        release.write_linked(snapshot, files)
        if stage == "replay":
            command(folder, stage, "hence", "verify", request, snapshot)
            manifest = json.loads(files["manifest.json"])
            result = dict(tree_sha256=digest, axioms=manifest["axioms"],
                          modules=len(manifest["modules"]), toolchain=manifest["toolchain"])
        else:
            option = [] if case == "baseline" else ["--" + case]
            raw = command(folder, stage, "test_pool_settlement", *option, snapshot)
            result = json.loads(raw)[case]
        if release.linked_package(snapshot) != files or release.linked_package(target) != files:
            raise ValueError("package changed during " + stage)
        if request.read_bytes() != source:
            raise ValueError("approved source changed during " + stage)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="build, prove, replay and execute")
    mode.add_argument("--replay", action="store_true", help="recheck and execute existing packages")
    parser.add_argument("--only", choices=CASES, nargs="+", default=CASES)
    parser.add_argument("--out", type=Path, default=release.WORK / "beta-pools")
    args = parser.parse_args()
    if len(set(args.only)) != len(args.only):
        parser.error("duplicate case")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "PYTHONPATH", "PYTHONOPTIMIZE"):
        os.environ.pop(key, None)
    out = args.out.resolve()
    # Stable retains one audited Lake build. Verify the relocated package
    # before another edit invalidates its modules. Each verify still invokes
    # the independent CLI and replays the complete module set.
    groups = [("parse",), ("preflight",)]
    if args.full:
        groups.extend([("build",), ("proof", "replay"), ("execution",)])
    elif args.replay:
        groups.extend([("replay",), ("execution",)])
    active = tuple(stage for group in groups for stage in group)
    source = SOURCE.read_bytes().decode()
    sources = {case: approved(case, source) for case in args.only}
    rows = {}
    for case, raw in sources.items():
        folder = out / case
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "approved.hence").write_bytes(raw)
        row = {stage: dict(status="blocked" if stage in active else "unrequested") for stage in STAGES}
        rows[case] = dict(row, source_sha256=release.sha(raw))

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()

    report = dict(revision=git("rev-parse", "HEAD"), dirty=bool(git("status", "--porcelain")),
                  selected=len(rows), total=len(CASES), stages=active, cases=rows, seconds={})
    started = monotonic()

    def save():
        report["elapsed_seconds"] = round(monotonic()-started, 3)
        report["counts"] = {
            stage: {state: sum(r[stage]["status"] == state for r in rows.values())
                    for state in ("passed", "failed", "blocked", "unrequested")} for stage in STAGES}
        release.dump(out / "report.json", report)

    def run_one(stage, case, row):
        print(f"{case} {stage}", file=sys.stderr, flush=True)
        start = monotonic()
        try:
            result = evaluate(stage, case, out / case, sources[case], row)
            row[stage] = dict(status="passed", result=result)
        except (Exception, SystemExit) as exc:
            row[stage] = dict(status="failed", message=str(exc)[-1500:])
        elapsed = round(monotonic()-start, 3)
        row[stage]["seconds"] = elapsed
        report["seconds"][stage] = round(report["seconds"].get(stage, 0) + elapsed, 3)
        save()

    plan = None
    for group in groups:
        stage = group[0]
        batch = {case: row for case, row in rows.items()
                 if all(row[prior]["status"] == "passed" for prior in active[:active.index(stage)])}
        if not batch:
            break
        if stage in ("parse", "preflight"):
            start = monotonic()
            try:
                plan = preflight(stage, batch, sources, out, plan)
            except (Exception, SystemExit) as exc:
                for row in batch.values():
                    row[stage] = dict(status="failed", message=str(exc)[-1500:])
            report["seconds"][stage] = round(monotonic()-start, 3)
            save()
        else:
            for case, row in batch.items():
                for step in group:
                    run_one(step, case, row)
                    if row[step]["status"] != "passed":
                        break
        for step in group:
            if step in report["seconds"]:
                print(f"{step} {report['counts'][step]['passed']}/{len(rows)}", file=sys.stderr)
    print(json.dumps(report, indent=2))
    return int(report["counts"][active[-1]]["passed"] != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())
