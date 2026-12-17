"""Replay the Pool project and strict whole-image reference pairs from fresh constructors."""
import argparse
import csv
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import project_market_replay as pr
import project_pool as pp

pm = pp.pm
OUT = pp.OUT / "compilers"
PROJECTS = {"PoolLeanOps": "compact", "PoolAuto": "auto", "PoolMinimax": "minimax"}


def settings(folder):
    with (folder / "settings.tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def competitors(versions, sources):
    """Freeze choices before the project run. Rebuild and match both standalone images."""
    profile = pm.liq.SHARE
    choices = pm.selected(profile)
    folders = (profile.out, pm.tok.OUT / "strict")
    fixtures = [pr.metadata(folder) for folder in folders]
    abis = tuple(f["abi"] for f in fixtures)
    builds = pm.references(None, abis, choices, sources, profile)
    for i, (folder, fixture, name) in enumerate(zip(folders, fixtures, ("SharePool", "Token"), strict=True)):
        assert fixture["tools"] == versions and fixture["hardfork"] == "Cancun"
        assert sources[name].items() <= fixture["sources"].items()
        ids = {r["setting"]: r["image"] for r in settings(folder)}
        for key in {p[i] for p in choices}:
            expected = fixture["images"][ids[key]]
            for kind, blob in zip(("creation", "runtime"), builds[i][key], strict=True):
                assert pm.digest(blob) == expected[kind+"_sha256"], key
    with TemporaryDirectory() as tmp:
        paths = tuple(Path(tmp) / part for part in pm.PARTS)
        for dest, abi in zip(paths, abis, strict=True):
            dest.mkdir()
            (dest / "abi.json").write_text(json.dumps(abi))
        for pair, goals in choices.items():
            for key, variants, dest in zip(pair, builds, paths, strict=True):
                for part, blob in zip(("creation", "runtime"), variants[key], strict=True):
                    (dest / (part+".hex")).write_text(blob.hex())
            yield "-".join((pair[0].split("/")[0], *goals)), pair, paths, abis


def history(versions):
    workload = pr.history.read(pp.OUT / "history.jsonl", pp.ROLES[-1], pp.ROLES[:-1], [1, 1])
    saved = pr.metadata(pp.OUT)
    assert saved["versions"] == versions and saved["history"] == workload.report()
    return workload, saved["stateChecks"]


def observe(workload, checks, label, paths, abis):
    h, _ = pp.exercise(paths, abis)
    assert h.steps == workload.trace, f"{label}: observable history changed"
    assert checks == dict(count=len(h.reads), sha256=pm.digest(json.dumps(
        h.reads, sort_keys=True, separators=(",", ":")).encode())), label
    return h.gas


def gas_table(workload, columns):
    keys = ("index", "group", "role", "method", "ok")
    gas = [[*keys, "children", "logs", *columns]]
    for t, values in zip(workload.trace, zip(*columns.values(), strict=True), strict=True):
        gas.append([*(t[k] for k in keys), len(t["children"]), len(t["logs"]), *values])
    return pm.tsv(gas)


def prepare(root):
    """Stage candidate receipts when a compiler change invalidates the archived gas."""
    workload, checks = history(pm.toolchain.activate())
    root.mkdir(parents=True, exist_ok=False)
    plans = [pm.fixed_project.read(pm.EXAMPLES / (label+".json")) for label in PROJECTS]
    programs = pm.fixed_project.generate_many(
        [(plan, [src.read_text() for src in plan.paths]) for plan in plans], "native")
    for (label, sub), prog in zip(PROJECTS.items(), programs, strict=True):
        with TemporaryDirectory() as tmp:
            paths = tuple(Path(tmp) / part for part in pm.PARTS)
            for dest, (_, _, files) in zip(paths, prog.items, strict=True):
                dest.mkdir()
                for file in ("abi.json", "creation.hex", "runtime.hex"):
                    (dest / file).write_text(files[file])
            abis = tuple(json.loads((p / "abi.json").read_bytes()) for p in paths)
            used = observe(workload, checks, label, paths, abis)
        (root / sub).mkdir()
        candidate = root / sub / "gas.tsv"
        candidate.write_text(gas_table(workload, {label: used}))
        print(candidate, sum(used), "gas before certification")


def measure(root, lean):
    versions = pm.toolchain.activate()
    workload, checks = history(versions)
    meta = dict(versions=versions, hardfork="Cancun", stateChecks=checks, sources={},
                historySHA256=workload.digest, images={})
    summary = [["image", "client", "token", *pm.GROUPS, *pr.COSTS]]
    columns, images = {}, {}

    def run(label, pair, paths, abis):
        used = observe(workload, checks, label, paths, abis)
        groups = dict.fromkeys(pm.GROUPS, 0)
        for s, gas in zip(workload.trace, used, strict=True):
            groups[s["group"]] += gas
        deploy = groups["deployMarket"] + groups["deployToken"]
        assert sum(groups.values()) == sum(used) and label not in columns
        summary.append([label, *pair, *groups.values(), deploy, sum(used)-deploy, sum(used)])
        columns[label] = used
        images[label] = tuple(pm.code(p) for p in paths)
        meta["images"][label] = {k: pm.fingerprints(v) for k, v in zip(pm.PARTS, images[label], strict=True)}

    for label, sub in PROJECTS.items():
        folder = pp.OUT / sub
        plan = pm.fixed_project.read(pm.EXAMPLES / (label+".json"))
        paths, abis, info = pm.checked_images(root / label, plan, pm.liq.SHARE)
        assert info["history"]["sha256"] == workload.digest
        row, = settings(folder)
        assert row["image"] == label
        published = pr.metadata(folder)
        assert published["compilerOptions"] == plan.profiles and published["versions"] == versions
        assert published["historySHA256"] == workload.digest
        assert published["forecasts"] == info["history"]["forecasts"]
        run(label, (row["client"], row["token"]), paths, abis)
        assert columns[label] == pr.replay.Replay(workload, folder / "gas.tsv", label).used
        assert meta["images"][label] == published["images"][label]
        assert summary[-1][3:] == [int(row[k]) for k in (*pm.GROUPS, *pr.COSTS)]
    for variant in competitors(versions, meta["sources"]):
        run(*variant)

    tables = {"settings.tsv": pm.tsv(summary), "gas.tsv": gas_table(workload, columns),
              "inputs.json": json.dumps(meta, indent=2, sort_keys=True)+"\n"}
    if lean:
        with TemporaryDirectory() as tmp:
            tsv = Path(tmp) / "gas.tsv"
            tsv.write_text(tables["gas.tsv"])
            rows = [pr.Case(r[0], tuple(r[-3:]), meta, pr.replay.Replay(workload, tsv, r[0]),
                            None, tuple(r[1:3])) for r in summary[1:]]
        pr.lake_build.build("FormalEVM.IR.Auto.Batch.ProjectReplay")
        pr.check(lean, pr.receipt_proof(rows, lambda c: images[c.label]))
    return tables


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="parent of " + ", ".join(PROJECTS) + ", or fresh staging directory")
    parser.add_argument("--lean", type=Path, help="check gas and effects in Lean and write a fresh .lean file")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--prepare-gas", action="store_true", help="stage uncertified Fixed gas tables for review")
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    if args.prepare_gas:
        if args.lean or args.root.exists():
            parser.error("--prepare-gas needs a fresh directory and cannot issue a certificate")
        return prepare(args.root)
    if args.lean:
        pr.auto_trust.check_output(args.lean, "native")
    tables = measure(args.root, args.lean)
    print(tables["settings.tsv"], end="")
    for name, text in tables.items():
        if args.write:
            OUT.mkdir(parents=True, exist_ok=True)
            (OUT / name).write_text(text)
        if args.check:
            assert (OUT / name).read_bytes() == text.encode(), f"{name} differs"


if __name__ == "__main__":
    main()
