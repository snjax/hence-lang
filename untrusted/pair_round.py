"""Pin two external Auto submissions, then check them with a separately pinned npm archive.

See docs/pair-round.md. A local replay cannot attest who wrote the projects or when.
"""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import stat
import sys
from tempfile import TemporaryDirectory

from property_pairs import ROOT, check_model, require, run, sha, stamp

sys.path.insert(0, str(ROOT / "scripts"))
import test_auto_holdouts as scenarios

ROLES = ("vault", "market")
IDENT = scenarios.IDENT


def encode(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def read(path, limit, directory=None):
    """Snapshot ordinary files only, including in the presence of renamed inputs."""
    def opener(name, flags):
        return os.open(name, flags | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)

    with open(path, "rb", opener=opener) as f:
        info = os.fstat(f.fileno())
        require(stat.S_ISREG(info.st_mode), f"not a regular file: {path}")
        require(directory is None or info.st_nlink == 1, f"linked submission file: {path}")
        data = f.read(limit + 1)
        require(0 < len(data) <= limit, f"empty or oversized file: {path}")
        return data


def submission(path):
    # Only the three data files can cross into the private CLI working directory.
    require(path.absolute() == path.resolve(strict=True), "use a direct directory path")
    fd = os.open(path, os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        names = set(os.listdir(fd))
        required = {"paths.json", "scenarios.json"}
        require(required < names and len(names) == 3, f"expected one .hence, paths.json and scenarios.json in {path}")
        source, = names - required
        require(re.fullmatch(IDENT + r"\.hence", source), "expected Name.hence")
        files = {source: read(source, 16384, fd), "paths.json": read("paths.json", 65536, fd),
                 "scenarios.json": read("scenarios.json", 1 << 20, fd)}
    finally:
        os.close(fd)
    witness = json.loads(files["paths.json"], object_pairs_hook=unique)
    history = json.loads(files["scenarios.json"], object_pairs_hook=unique)
    parsed = scenarios.parse_histories(history, witness)
    return source, files, parsed


def seal(dirs, commit, digest, fields):
    require(__debug__, "enable test assertions")
    require(re.fullmatch("[0-9a-f]{40}", commit), "expected full candidate commit")
    require(re.fullmatch("[0-9a-f]{64}", digest), "expected archive SHA-256")
    projects, inputs = {}, {}
    for role in ROLES:
        cols = fields[role]
        require(isinstance(cols, list) and len(cols) >= 2 and (role == "market" or len(cols) == 2)
                and all(isinstance(c, str) and re.fullmatch(IDENT, c) for c in cols)
                and len(set(cols)) == len(cols), f"expected distinct {role} field names")
        source, files, parsed = submission(dirs[role])
        hashes = {name: sha(raw) for name, raw in files.items()}
        projects[role] = dict(source=source, fields=cols, files=hashes)
        inputs[role] = files, parsed
    a, b = projects.values()
    require(a["source"] != b["source"] and a["files"][a["source"]] != b["files"][b["source"]],
            "expected two distinct projects")
    return dict(schema="hence.pair.v1", candidateCommit=commit, archiveSha256=digest,
                projects=projects), inputs


def review(manifest):
    # Keep this out of the sealed submission. Today's tests may include a formerly unseen pair.
    known = {sha(p.read_bytes()) for p in (ROOT / "tests/auto").glob("holdout-*/**/*.hence")}
    if any(p["files"][p["source"]] in known for p in manifest["projects"].values()):
        return "known-regression"
    return "external-review-required"


def validate(dirs, manifest, pin, archive, digest, commit):
    raw = read(manifest, 1 << 16)
    require(sha(raw) == pin, "pair manifest digest mismatch")
    data = json.loads(raw, object_pairs_hook=unique)
    fields = {role: data["projects"][role]["fields"] for role in ROLES}
    expected, inputs = seal(dirs, commit, digest, fields)
    require(raw == encode(expected), "pair manifest differs from submissions or approved archive")
    package = read(archive, 1 << 28)
    require(sha(package) == digest, "archive digest mismatch")
    return expected, inputs, package


@contextmanager
def installed(work, out, archive, anvil):
    """Only the separately approved archive and the pinned Anvil are executable inputs."""
    tarball = work / "candidate.tgz"
    tarball.write_bytes(archive)
    binary = work / "anvil-bin"
    binary.mkdir()
    node = binary / "anvil"
    node.write_bytes(read(anvil, 1 << 27))
    version, digest, *_ = scenarios.toolchain.TOOLS["anvil"]
    scenarios.toolchain.verify(node, digest)
    node.chmod(0o700)
    prefix = work / "global"
    env = os.environ.copy()
    try:
        os.environ.update(XDG_CACHE_HOME=str(work / "cache"), LEAN_NUM_THREADS="2",
                          HENCE_REPLAY_THREADS="2", LEAN_WORKERS="2")
        run(out, "install", "npm", "install", "--prefix", prefix, "--cache", work / "npm-cache",
            "--global", "--offline", "--ignore-scripts", tarball)
        cli = prefix / "bin/hence"
        run(out, "version", cli, "--version", markers=("hence ",))
        os.environ["PATH"] = str(binary) + os.pathsep + env["PATH"]
        yield cli, dict(version=version, sha256=digest, hardfork="Cancun")
    finally:
        os.environ.clear()
        os.environ.update(env)


def record(folder, stage, label):
    prefix = label + "  "
    lines = (folder / (stage + ".log")).read_text().splitlines()
    rows = [x.removeprefix(prefix) for x in lines if x.startswith(prefix)]
    require(len(rows) == 1, f"expected one {stage} {label} record")
    return json.loads(rows[0], object_pairs_hook=unique)


def qualified(folder, project, witness):
    pkg = folder / "relocated"
    report = record(folder, "build", "Conformance")
    require(report == record(folder, "verify", "Conformance"), "qualification changed after relocation")
    require(report["schema"] == "hence.auto.conformance.v1" and report["fork"] == "Cancun"
            and report["trust"] == {k: {"policy": "kernel"} for k in ("delivery", "gas", "paths")},
            "unexpected Auto profile or trust policy")
    source_hash = project["files"][project["source"]]
    require(report["sourceSha256"] == source_hash, "different source in qualification")
    for key, name in (("source", "source.hence"), ("manifest", "manifest.json"), ("abi", "abi.json"),
                      ("layout", "plan.json"), ("creation", "creation.hex"), ("runtime", "runtime.hex")):
        raw = (pkg / name).read_bytes()
        if name.endswith(".hex"):
            raw = bytes.fromhex(raw.decode().removeprefix("0x"))
        require(raw and sha(raw) == report[key + "Sha256"], f"changed {name}")
    files = json.loads((pkg / "manifest.json").read_bytes(), object_pairs_hook=unique)
    expect = {"source.hence", "creation.hex", "runtime.hex", "abi.json", "plan.json", "AutoProof.lean"}
    require(files.keys() == expect and all(sha((pkg / k).read_bytes()) == files[k] for k in expect),
            "incorrect package manifest")
    for stage in ("build", "verify"):
        entry = record(folder, stage, "Entry coverage")
        require(entry["witness"] == witness and all(entry[k] == report[k] for k in
                ("sourceSha256", "runtimeSha256", "creationSha256")), f"changed {stage} entry coverage")
    checks = report["obligations"]
    for key in ("binding", "uniqueState", "dispatch", "trailingData", "writes", "rollbackAndNoCalls",
                "history", "reachableEntries"):
        require(checks[key]["status"] == "proved", f"unproved {key}")
    for key in ("creationBudget", "fundedOutcome"):
        require(checks[key]["status"] == "conditional" and checks[key]["premises"], f"missing {key}")
    reachable = checks["reachableEntries"]
    gas = checks["fundedOutcome"]["methods"]
    require(reachable["witnessSha256"] == sha(encode(witness))
            and reachable["steps"] == {k: len(v) for k, v in witness["paths"].items()}
            and gas.keys() == witness["paths"].keys() and min(gas.values()) > 0
            and checks["creationBudget"]["base"] > 0, "unexpected paths or gas bounds")
    return report


def check_project(out, cli, role, project, inputs):
    files, parsed = inputs
    folder = out / role
    folder.mkdir()
    for name, data in files.items():
        (folder / name).write_bytes(data)
    source = folder / project["source"]
    fields = project["fields"]
    claim = ("--nondecreasing-ratio", *fields) if role == "vault" else ("--constant", " + ".join(fields))
    model = folder / "Model.lean"
    prove = ("prove", source, "--engine", "alpha", *claim, "--out", model)
    run(folder, "explain", cli, "explain", source, "--engine", "auto")
    lines = (folder / "explain.log").read_text().splitlines()
    require([s for s in lines if s.startswith("Contract  ")] == ["Contract  " + source.stem],
            f"expected contract {source.stem}")
    run(folder, "model", cli, *prove)
    check_model(model, files[source.name])
    saved = stamp(model)
    pkg = folder / "relocated"
    flags = ("--engine", "auto", "--qualify", "--paths", folder / "paths.json")
    run(folder, "build", cli, "build", source, folder / "built", *flags)
    (folder / "built").rename(pkg)
    run(folder, "verify", cli, "verify", source, pkg, *flags)
    run(folder, "claim", cli, *prove, "--check", "--package", pkg,
        markers=("Verified existing property proof with strict replay.", "each World receipt"))
    report = qualified(folder, project, json.loads(files["paths.json"]))
    require(stamp(model) == saved, "model proof changed on replay")
    require(all((folder / name).read_bytes() == data for name, data in files.items()), "inputs changed on replay")
    with scenarios.chain.anvil() as rpc:
        scenarios.check_gas_schedule(rpc)
        replay = scenarios.run_case(rpc, pkg, parsed, report["sourceSha256"])
    for key in ("runtime", "creation"):
        require(replay[key + "SHA256"] == report[key + "Sha256"], f"{key} changed before Anvil replay")
    (folder / "receipts.json").write_bytes(encode(replay))
    rows = [row for trace in replay["traces"] for row in trace["steps"]]
    counts = {key: sum(row["outcome"] == key for row in rows) for key in ("deploy", "success", "revert")}
    return dict(claim=claim, conformance=report, modelSha256=saved[0],
                transactions=counts, getterChecks=replay["getterChecks"])


def execute(out, manifest, inputs, archive, anvil):
    require(sha(archive) == manifest["archiveSha256"], "archive changed before installation")
    out.mkdir(mode=0o700)
    (out / "pair.json").write_bytes(encode(manifest))
    projects = {}
    with TemporaryDirectory(prefix="hence-pair-") as tmp:
        with installed(Path(tmp), out, archive, anvil) as (cli, tool):
            for role in ROLES:
                projects[role] = check_project(out, cli, role, manifest["projects"][role], inputs[role])
    files = {str(f.relative_to(out)): sha(f.read_bytes()) for f in out.rglob("*") if f.is_file()}
    require(files["pair.json"] == sha(encode(manifest)), "sealed pair changed during replay")
    report = dict(result="replay-passed", review=review(manifest), authorAndTimingVerified=False,
                  candidateCommit=manifest["candidateCommit"], archiveSha256=manifest["archiveSha256"],
                  manifestSha256=sha(encode(manifest)), files=files, projects=projects, anvil=tool)
    (out / "report.json").write_bytes(encode(report))
    print(out / "report.json", report["review"], flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for name in ("freeze", "validate", "run"):
        cmd = modes.add_parser(name)
        cmd.add_argument("--candidate-commit", required=True)
        cmd.add_argument("--archive-sha256", required=True)
        for role in ROLES:
            cmd.add_argument("--" + role, type=Path, required=True)
        if name == "freeze":
            cmd.add_argument("--ratio", nargs=2, required=True)
            cmd.add_argument("--constant", nargs="+", required=True)
        else:
            cmd.add_argument("--archive", type=Path, required=True)
            cmd.add_argument("--manifest", type=Path, required=True)
            cmd.add_argument("--manifest-sha256", required=True)
        if name == "run":
            cmd.add_argument("--anvil", type=Path, default=scenarios.toolchain.BIN / "anvil")
            cmd.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    dirs = {role: getattr(args, role) for role in ROLES}
    try:
        if args.mode == "freeze":
            fields = dict(vault=args.ratio, market=args.constant)
            manifest, _ = seal(dirs, args.candidate_commit, args.archive_sha256, fields)
            sys.stdout.buffer.write(encode(manifest))
            return
        data = validate(dirs, args.manifest, args.manifest_sha256, args.archive,
                        args.archive_sha256, args.candidate_commit)
        if args.mode == "validate":
            print("Validated inputs only.", review(data[0]))
            return
        out = args.out.absolute()
        require(out == out.resolve() and not any(out.is_relative_to(d.absolute()) for d in dirs.values()),
                "use a fresh output directory outside the submissions")
        execute(out, *data, args.anvil)
    except (OSError, AssertionError, ValueError, TypeError, KeyError, IndexError, AttributeError, RuntimeError) as exc:
        parser.exit(1, f"Pair check failed ({type(exc).__name__}) {exc}\n")


if __name__ == "__main__":
    main()
