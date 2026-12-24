"""Measure real Hence builds and independent replays. Never install a proof cache.

theorem_inputs compares each run to the first build. Count theorem records in the
three generated modules passed to leanchecker, including compiler-generated proofs.
The kernel can skip duplicates already imported. These counts measure inputs.
changed means Lean's ConstantInfo comparison found a different record. For equal
records, dependency_changed follows references in local types and bodies. External
imports are outside this comparison. local_unchanged gives no permission to reuse a
proof. Removed records are excluded from total. Copy time (snapshot_s) overlaps
the measured CLI and is included in wall_s. The comparison runs after all timings.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts/hence_alpha.py"
MODULES = ["Certificate", "Expected", "Request"]
CASES = {
    "Surcharge": ("Surcharge.hence", b"extra / 100", b"extra / 200"),
    "ProRata": ("ProRata.hence", b"x * 997", b"x * 996"),
    "Token": ("fixed/Token.hence",
              b"if limit(owner, spender) != 2^256 - 1 {\n      limit(owner, spender) -= amount\n    }",
              b"limit(owner, spender) -= amount"),
}


def save_inputs(directory, env, modules):
    # The CLI checks the same private images before and after replay. Keep
    # short-lived copies outside the package and Lean's search path.
    base = Path(env["LEAN_PATH"].split(os.pathsep, 1)[0])
    for module in modules:
        if module not in MODULES:
            raise ValueError(f"Unexpected replay input {module}")
        for suffix in ("", ".server", ".private"):
            path = base / (module + ".olean" + suffix)
            if suffix and not path.exists():
                break
            with path.open("rb") as source, (directory / path.name).open("xb") as out:
                shutil.copyfileobj(source, out)


def measure(output, args):
    """One CLI invocation per interpreter, including independent child RSS accounting."""
    run = subprocess.run
    events = []
    directory = output.with_suffix(".inputs")
    directory.mkdir()
    started = time.monotonic()

    def observed(command, *pos, **kw):
        begin = time.monotonic()
        proc = run(command, *pos, **kw)
        end = time.monotonic()
        cmd = list(map(str, command))
        event = {"start_s": round(begin - started, 4), "elapsed_s": round(end - begin, 4)}
        if cmd[:2] == ["lake", "build"]:
            event["phase"] = "imports"
        elif cmd[:3] == ["lake", "env", "lean"]:
            event["phase"] = "discover" if "scripts/HenceCLI.lean" in cmd else "plan"
        elif cmd[:2] == ["lean", "--trust=0"] and "-o" in cmd:
            path = Path(cmd[-1])
            # A stable proxy for generated goals, not a count of tactic subgoals.
            declarations = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+", path.read_text(), re.M)
            event.update(phase="compile", module=path.stem, theorem_declarations=len(declarations))
        elif cmd[:2] == ["leanchecker", "-v"]:
            event.update(phase="replay", modules=re.findall(r"^replaying (\S+)$", proc.stdout, re.M))
            if proc.returncode == 0:
                save_inputs(directory, kw["env"], event["modules"])
                event["snapshot_s"] = round(time.monotonic() - end, 6)
        else:
            return proc
        event["exit"] = proc.returncode
        events.append(event)
        return proc

    sys.path[0] = str(CLI.parent)
    sys.argv = [str(CLI), *args]
    subprocess.run = observed
    try:
        runpy.run_path(str(CLI), run_name="__main__")
    finally:
        subprocess.run = run
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    with output.open("x") as stream:
        json.dump({"largest_child_rss_kib": peak, "events": sorted(events, key=lambda e: e["start_s"])}, stream)


def require_replay(events):
    compiled = sorted(e["module"] for e in events if e["phase"] == "compile")
    replayed = sorted(m for e in events if e["phase"] == "replay" for m in e["modules"])
    if compiled != MODULES or replayed != MODULES or any(e["exit"] for e in events):
        raise ValueError(f"Incomplete replay: compiled {compiled}, replayed {replayed}")


def theorem_inputs(directories):
    """Observe the already checked objects once, outside the timed processes."""
    result = subprocess.run(["lean", "--run", "bench/ReplayDelta.lean", *directories],
                            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f"Replay input comparison failed\n{result.stdout}")
    reports = [json.loads(line) for line in result.stdout.splitlines()]
    if len(reports) != len(directories) or any(sorted(row) != MODULES for row in reports):
        raise ValueError("Incomplete replay input comparison")
    return reports


def invoke(mode, source, package):
    trace = package.with_name(package.name + "-" + mode + ".json")
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "_measure", str(trace),
           mode, str(source), str(package), "--trust", "native"]
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    elapsed = round(time.monotonic() - start, 4)
    if result.returncode:
        raise RuntimeError(f"{mode} {source.name} failed\n{result.stdout}")
    report = json.loads(trace.read_bytes())
    require_replay(report["events"])
    print(f"{source.stem} {package.name} {mode}: {elapsed}s", file=sys.stderr, flush=True)
    return {"wall_s": elapsed, **report}


def reject(source, package, reasons):
    # Run the ordinary CLI without timing hooks for negative controls.
    result = subprocess.run([sys.executable, "-B", str(CLI), "verify", str(source), str(package),
                             "--trust", "native"], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode != 1 or not any("hence: " + msg in result.stdout.splitlines() for msg in reasons):
        raise ValueError(f"Expected rejection for {reasons}, got {result.returncode}\n{result.stdout}")


def snapshot(package):
    files = list(package.iterdir())
    if package.is_symlink() or any(f.is_symlink() or not f.is_file() for f in files):
        raise ValueError("Expected a flat package of regular files")
    return {f.name: f.read_bytes() for f in files}


def controls(source, edited, previous, current):
    if current["abi.json"] != previous["abi.json"]:
        raise ValueError("Edit changed the ABI")
    for name in ("creation.hex", "runtime.hex"):
        if (bytes.fromhex(current[name].decode().removeprefix("0x")) ==
                bytes.fromhex(previous[name].decode().removeprefix("0x"))):
            raise ValueError(f"Edit did not change {name}")
    book = "Expected.lean" in current
    reject(source, edited.parent / "rebuild",
           ("creation.hex differs from local compilation", "runtime.hex differs from local compilation")
           if book else ("source mismatch",))
    # Keep the new source and bytes. Substitute only the old proof, repairing its public hash.
    proof = "Expected.lean" if book else "AutoProof.lean"
    mixed = edited.parent / "mixed"
    mixed.mkdir()
    files = {**current, proof: previous[proof]}
    if not book:
        hashes = json.loads(files["manifest.json"])
        hashes[proof] = hashlib.sha256(files[proof]).hexdigest()
        files["manifest.json"] = (json.dumps(hashes, sort_keys=True, indent=2) + "\n").encode()
    for name, raw in files.items():
        (mixed / name).write_bytes(raw)
    reject(source, mixed, ("Expected.lean differs from local compilation",) if book
           else ("proof differs from required statement",))


def sample(case, tmp):
    example, before, after = CASES[case]
    path = ROOT / "examples" / example
    source = tmp / path.name
    original = path.read_bytes()
    if original.count(before) != 1:
        raise ValueError(f"Update the benchmark edit for {path}")
    rows = {}
    for stage in ("first", "rebuild", "edit"):
        package = tmp / stage
        raw = original if stage != "edit" else original.replace(before, after)
        if stage != "rebuild":
            source.write_bytes(raw)
        build = invoke("build", source, package)
        if source.read_bytes() != raw:
            raise ValueError("Build changed its input")
        files = snapshot(package)
        verify = invoke("verify", source, package)
        if source.read_bytes() != raw or snapshot(package) != files:
            raise ValueError("Verification changed its inputs")
        if stage == "first":
            baseline = files
        elif stage == "rebuild":
            if baseline != files:
                raise ValueError("Unchanged rebuild did not reproduce the package")
        else:
            controls(source, package, baseline, files)
        trust = json.loads(files["trust.json"])
        if trust["policy"] != "native" or trust["theorem"] != "Hence.Request.delivered":
            raise ValueError("Unexpected policy or delivery theorem")
        rows[stage] = {"source_sha256": hashlib.sha256(raw).hexdigest(),
                       "trusted_facts": Counter(f["provider"] for f in trust["additional"]),
                       "build": build, "verify": verify}
    runs = [(stage, mode) for stage in rows for mode in ("build", "verify")]
    reports = theorem_inputs([tmp / f"{stage}-{mode}.inputs" for stage, mode in runs])
    for (stage, mode), report in zip(runs, reports, strict=True):
        rows[stage][mode]["theorem_inputs"] = report
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", choices=CASES, nargs="+")
    parser.add_argument("--cold", action="store_true", help="Require empty local build directory and one case")
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("This benchmark reports Linux child peak RSS in KiB")
    if args.cold and (len(args.cases) != 1 or (ROOT / ".lake/build").exists()):
        parser.error("--cold requires a fresh checkout without .lake/build and a single case")
    if len(set(args.cases)) != len(args.cases):
        parser.error("Use each case once")
    reports = {}
    for case in args.cases:
        with TemporaryDirectory() as tmp:
            lib = ROOT / ".lake/build/lib/lean/Hence"
            initial = sum(1 for _ in lib.rglob("*.olean"))
            runs = sample(case, Path(tmp))
            reports[case] = {"initial_imports": initial, "final_imports": sum(1 for _ in lib.rglob("*.olean")),
                             "runs": runs}
    print(json.dumps({"cold": args.cold, "lean_threads": os.environ.get("LEAN_NUM_THREADS"),
                      "policy": "native", "cases": reports}, indent=2))


if __name__ == "__main__":
    if sys.argv[1:2] == ["_measure"]:
        measure(Path(sys.argv[2]), sys.argv[3:])
    else:
        main()
