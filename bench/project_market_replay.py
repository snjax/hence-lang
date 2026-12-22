"""Rebuild competing project images, then check each workload and its gas deltas in Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import project_market as pm

sys.path.insert(0, str(pm.liq.ROOT / "scripts"))
import auto_trust
import fixed_project_history as history
import fixed_project_replay as replay
import lake_build
import verify

MARKET = pm.EXAMPLES / "LiquidityMarket.lean"
FIELDS = pm.ROLES[:-1]
INDICES = [1] * len(FIELDS)
TOOLS = ("solc", "solar", "lithe")
MODULES = ("Hence.IR.Auto.Batch.Layout", "Hence.IR.Auto.Batch.ModelReplay")
COSTS = ("deploy", "calls", "total")


@dataclass
class Receipts:
    steps: list[str]
    used: list[int]


@dataclass
class Case:
    label: str
    costs: tuple
    info: dict
    receipt: replay.Replay | Receipts
    folder: Path | None
    settings: tuple


def metadata(path):
    return json.loads((path / "inputs.json").read_bytes())


def cases(key, tools, candidates, versions):
    check = metadata(pm.OUT / "holdout")
    if check["sources"]["project"][MARKET.name] != pm.digest(MARKET.read_bytes()):
        raise ValueError("market DSL differs from published source")
    folder = pm.OUT if key == "market" else pm.OUT / "holdout"
    workload = history.read(folder / "history.jsonl", pm.ROLES[-1], FIELDS, INDICES)
    if workload.summary() != check["training" if key == "market" else key]:
        raise ValueError(f"workload differs from published {key}")
    rows = {}
    for name, build, train, held in [*candidates, (None, None, folder, folder)]:
        if name in rows:
            raise ValueError(f"repeated candidate {name!r}")
        path = Path(train if key == "market" else held)
        info = metadata(path)
        if info["hardfork"] != "Cancun" or info["versions"] != versions:
            raise ValueError(f"toolchain mismatch in {path}")
        if info.get("historySHA256", workload.digest) != workload.digest:
            raise ValueError(f"wrong history in {path}")
        with (path / "settings.tsv").open() as f:
            for row in csv.DictReader(f, delimiter="\t"):
                label = row["image"]
                settings = (row["client"], row["token"])
                if name is not None:
                    if label != name:
                        continue
                elif not all(setting.split("/")[0] in tools for setting in settings):
                    continue
                if not re.fullmatch("[A-Za-z0-9-]+", label) or label in rows:
                    raise ValueError(f"invalid or repeated image name {label!r}")
                receipt = replay.Replay(workload, path / "gas.tsv", label)
                rows[label] = Case(label, tuple(int(row[c]) for c in COSTS), info,
                                   receipt, Path(build) if build else None, settings)
        if name is not None and name not in rows:
            raise ValueError(f"{name} not found in {path}")
    found = {c.settings[0].split("/")[0] for c in rows.values() if c.folder is None}
    if found != set(tools):
        raise ValueError(f"missing compiler pairs in {key}")
    return list(rows.values())


def references(workloads):
    abis = [metadata(p)["abi"] for p in (pm.liq.MARKET.out, pm.tok.OUT / "strict")]
    sources = {}
    choices = [c.settings for rows in workloads.values() for c in rows if c.folder is None]
    builds = pm.references(None, abis, choices, sources)
    return builds, sources


def images(case, builds, sources):
    if case.folder is not None:
        selected = [pm.code(case.folder / part) for part in pm.PARTS]
    else:
        selected = [b[c] for b, c in zip(builds, case.settings, strict=True)]
        for name, setting in zip(("LiquidityMarket", "Token"), case.settings, strict=True):
            ext = ".lithe" if setting.startswith("lithe/") else ".sol"
            file = setting.split("/")[-1] + ext
            if case.info["sources"][name][file] != sources[name][file]:
                raise ValueError(f"source mismatch for {name}/{file}")
    expected = case.info["images"][case.label]
    if expected != {part: pm.fingerprints(image)
                    for part, image in zip(pm.PARTS, selected, strict=True)}:
        raise ValueError(f"image mismatch for {case.label}")
    return selected


def literal(data):
    return " ++ ".join(replay._bytes("0x" + data[i:i+1024].hex())
                       for i in range(0, len(data), 1024))


def delta(base, case):
    return tuple(x-y for x, y in zip(base.costs, case.costs, strict=True))


def render(rows, builds, sources):
    imports = "".join(f"import {module}\n" for module in MODULES)
    peers = ", ".join(f"(1, {rows[0].receipt.workload.addresses[f]})" for f in FIELDS)
    model = """def slots := flat_slots LiquidityMarket.State
def targets (s : LiquidityMarket.State) := [s.coinX, s.coinY, s.shares]
def model : Model LiquidityMarket.State where
  ctor := LiquidityMarket.init
  methods := LiquidityMarket.methods
  slots := slots
"""
    guards = f"""guard (binds model.ctor targets [{peers}] txs)
  guard ((firstDivergence v.code model txs).isNone)"""
    return receipt_proof(rows, lambda c: images(c, builds, sources),
                         imports=imports + MARKET.read_text(), model=model, guards=guards)


def receipt_proof(rows, select, *, imports="import Hence.IR.Auto.Batch.ProjectReplay\n",
                  model="", guards="guard ((firstFailure v.code txs).isNone)"):
    """Use one set of transactions for every variant, including constructor arguments."""
    base = rows[0]
    # CREATE results are parameters. Only the gas field will be replaced in Lean.
    steps = ",\n  ".join(base.receipt.steps)
    variants, expected, images = [], [], []
    for c in rows:
        if not re.fullmatch(r"[A-Za-z0-9_-]+", c.label):
            raise ValueError("Expected a benchmark image label")
        pair = select(c)
        if not images:
            images = [f"image{i}" for i in range(len(pair))]
        if not images or len(pair) != len(images):
            raise ValueError("Each variant must supply the same nonempty list of image roles")
        code = ", ".join(f"({literal(a)}, {literal(b)})" for a, b in pair)
        variants.append(f'⟨"{c.label}", [{code}], {c.receipt.used}⟩')
        expected.append(f'("{c.label}", {c.costs}, {delta(base, c)})')
    programs = ",\n  ".join(variants)
    totals = ",\n  ".join(expected)
    parameters = " ".join(images)
    pattern = ", ".join(f"(_, {i})" for i in images)
    return f"""{imports}
namespace Hence.Request
open IR.Auto.Batch.ProjectReplay
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 256
{model}
def workload ({parameters} : World.Bytes) : List Transaction := [
  {steps}]

structure Variant where
  label : String
  code : Images
  used : List Nat

def variants : List Variant := [
  {programs}]

abbrev Gas := Nat × Nat × Nat
abbrev Savings := Int × Int × Int
def measure (v : Variant) : Option Gas := do
  let [{pattern}] := v.code | none
  let ts := workload {parameters}
  guard (ts.length == v.used.length)
  let txs := List.zipWith (fun t n => {{ t with used := n }}) ts v.used
  {guards}
  let gas (deploy : Bool) :=
    ((txs.filter (fun t => t.deploy.isSome == deploy)).map (·.used)).sum
  return (gas true, gas false, (txs.map (·.used)).sum)

def compareGas : Option (List (String × Gas × Savings)) := do
  let costs ← variants.mapM measure
  let some (d, c, t) := costs.head? | none
  return variants.zipWith (fun v (x, y, z) =>
    (v.label, (x, y, z), ((d : Int) - x, (c : Int) - y, (t : Int) - z))) costs

theorem delivered : compareGas = some [
  {totals}] := by native_decide
end Hence.Request
set_option pp.fullNames true
"""


def check(dest, proof):
    source, audit = auto_trust.instrument(proof, "native", ("Request",))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "MarketReceipt.lean"
        path.write_text(source)
        proc = lake_build.run(pm.liq.ROOT, "env", "lean", "--trust=0", str(path),
                              text=True, capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"{dest}: {proc.stdout}{proc.stderr}")
    audit.collect(verify.delivered_axioms(proc.stdout), "", proc.stdout)
    auto_trust.publish(dest, proof, audit.report, announce=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--history", action="append", choices=("market", "holdout"))
    parser.add_argument("--tool", action="append", choices=TOOLS)
    parser.add_argument("--candidate", action="append", nargs=4, default=[],
                        metavar=("LABEL", "PROJECT", "MARKET_DIR", "HOLDOUT_DIR"),
                        help="prepend a project and its published measurements, first is baseline")
    parser.add_argument("--guided", type=Path, help="also include the MarketGuided project folder")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    if not __debug__:
        parser.error("compiler checks require Python assertions")
    if args.guided:
        args.candidate.append(("MarketGuided", args.guided, pm.OUT / "guided", pm.OUT / "holdout"))
    versions = pm.toolchain.activate()
    workloads = {key: cases(key, args.tool or TOOLS, args.candidate, versions)
                 for key in (args.history or ("market", "holdout"))}
    files = {key: args.output / (key + ".lean") for key in workloads}
    for dest in files.values():
        auto_trust.check_output(dest, "native")
    builds, sources = references(workloads)
    proofs = {k: render(rows, builds, sources) for k, rows in workloads.items()}
    lake_build.build(*MODULES, *(line.split()[1] for line in MARKET.read_text().splitlines()
                                if line.startswith("import ")))
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda k: check(files[k], proofs[k]), workloads))
    print("history\timage\ttx\tdeploy\tcalls\ttotal\tbaseMinusDeploy\tbaseMinusCalls\tbaseMinusTotal")
    for key, rows in workloads.items():
        for c in rows:
            print(key, c.label, len(c.receipt.used), *c.costs, *delta(rows[0], c), sep="\t")


if __name__ == "__main__":
    main()
