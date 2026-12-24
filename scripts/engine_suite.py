"""Build and kernel-replay fresh packages from the public compiler front ends."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Lock

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
EXAMPLES = {
    "AutoReserve": ("auto", "examples/auto/Reserve.hence"),
    "AutoReserveV2": ("auto", "examples/auto/ReserveV2.hence"),
    "AutoExtendedReserve": ("auto", "examples/auto/ExtendedReserve.hence"),
    "AutoDistribution": ("auto", "examples/auto/Distribution.hence"),
    "AutoBooking": ("auto", "examples/auto/Booking.hence"),
    "AutoGuardian": ("auto", "examples/auto/Guardian.hence"),
    "AutoGuardianV2": ("auto", "examples/auto/GuardianV2.hence"),
    "AutoTreasury": ("auto", "examples/auto/Treasury.hence"),
    "AutoTreasuryV2": ("auto", "examples/auto/TreasuryV2.hence"),
    "AutoOwner": ("auto", "examples/auto/Owner.hence"),
    "AutoAuthority": ("auto", "examples/auto/Authority.hence"),
    "AutoRegistration": ("auto", "examples/auto/Registration.hence"),
    "AutoSettlement": ("auto", "examples/auto/Settlement.hence"),
    "AutoPayout": ("auto", "examples/auto/Payout.hence"),
    "AutoProduct": ("auto", "examples/auto/Product.hence"),
    "AutoAllocation": ("auto", "examples/auto/Allocation.hence"),
    "Grant": ("auto", "examples/auto/Grant.hence"),
    "CheckedNextD": ("checked", "examples/checked/NextD.hence"),
    "SolverInvariant": ("solver", "examples/checked/solvers/Invariant.hence"),
    "PreparedReserve": ("prepared", "examples/checked/prepared/Reserve.hence"),
    "UpdatePair": ("update", "examples/checked/update/Pair.hence"),
    "UpdatePoolView": ("update", "examples/checked/update/PoolView.hence"),
    "PipelineQuote": ("pipeline", "examples/checked/pipeline/Quote.hence"),
    "LedgerSplit": ("ledger", "examples/ledgers/Split.hence"),
    "LedgerCredits": ("ledger", "examples/ledgers/Credits.hence"),
    "LedgerRestricted": ("ledger", "examples/ledgers/Restricted.hence"),
    "LedgerLiquidity": ("ledger", "examples/historical/LiquidityToken.hence"),
}
MIGRATIONS = {
    "AutoReserveUpgrade": ("AutoReserve", "AutoReserveV2"),
    "AutoReserveExtension": ("AutoReserve", "AutoExtendedReserve"),
    "AutoGuardianUpgrade": ("AutoGuardian", "AutoGuardianV2"),
    "AutoTreasuryUpgrade": ("AutoTreasury", "AutoTreasuryV2"),
}
RETENTION = {
    "AutoReserveUpgrade": "abi",
    "AutoReserveExtension": "behavior",
    "AutoGuardianUpgrade": "abi",
}
PROOFS = {
    "auto": ("AutoProof.lean", "Hence.Generated.verified"),
    "ledger": ("LedgerBundle.lean", "LedgerBundle.delivered"),
    "checked": ("Certificate.lean", "Hence.Certificate.certified"),
    "update": ("Certificate.lean", "Hence.Certificate.certified"),
    "pipeline": ("Certificate.lean", "Hence.Certificate.certified"),
    "prepared": ("Certificate.lean", "Hence.Certificate.certified"),
    "solver": ("Certificate.lean", "Hence.Certificate.certified"),
}


def files(profile):
    common = {"creation.hex", "runtime.hex", "abi.json", "plan.json", PROOFS[profile][0]}
    if profile in ("solver", "checked", "prepared", "pipeline", "update"):
        return common | {"meter.json"}
    return common | {"source.hence", "manifest.json"}


_report = Lock()


def run(label, profile, src, parent=None):
    with TemporaryDirectory(dir=WORK) as tmp:
        fresh = Path(tmp) / label
        if profile == "solver":
            args = ["scripts/checked.py", src, "--solver", "--controls", "--out", fresh]
        else:
            args = ["scripts/hence_alpha.py", "build", src, fresh, "--engine", profile]
        if label == "UpdatePoolView":
            args.extend(["--layout", Path(src).with_suffix(".layout.json")])
        if parent is not None:
            args.extend(["--layout-from", WORK / parent])
        proc = subprocess.run([sys.executable, "-B", *args], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        # The release reader consumes whole lines of evidence from this pipe.
        with _report:
            if proc.stdout:
                print(proc.stdout.rstrip("\n"), flush=True)
            proc.check_returncode()
            publish(label, fresh, files(profile))


def publish(label, fresh, expected):
    path = WORK / label
    if {p.name for p in fresh.iterdir()} != expected:
        raise ValueError(f"unexpected {label} contents")
    data = {p: (fresh / p).read_bytes() for p in expected}
    if path.is_symlink():
        raise ValueError(f"unexpected symlink at {path}")
    if path.exists():
        if ({p.name for p in path.iterdir()} != expected or
                any((path / k).is_symlink() or (path / k).read_bytes() != v
                    for k, v in data.items())):
            raise ValueError(f"generated package differs from {path}, move it and retry")
    else:
        fresh.rename(path)
    digest = {k: hashlib.sha256(v).hexdigest() for k, v in data.items()}
    print(f"Replayed {label}. SHA256 " + json.dumps(digest, sort_keys=True), flush=True)


def migration(label, first, second):
    # Record the exact pair of packages checked by the CLI. No previous
    # release or pre-existing migration certificate is needed.
    inputs = {name: hashlib.sha256((WORK / name / "manifest.json").read_bytes()).hexdigest()
              for name in (first, second)}
    with TemporaryDirectory(dir=WORK) as tmp:
        fresh = Path(tmp) / label
        fresh.mkdir()
        if label == "AutoTreasuryUpgrade":
            args = ["scripts/test_auto_batch.py", "--packages", WORK / first, WORK / second]
        else:
            args = ["scripts/hence_alpha.py", "upgrade", EXAMPLES[first][1], WORK / first,
                    EXAMPLES[second][1], WORK / second]
            if label in RETENTION:
                args.append("--keep-" + RETENTION[label])
                inputs["retention"] = RETENTION[label]
        subprocess.run([sys.executable, "-B", *args, "--out", fresh / "Upgrade.lean"],
                       cwd=ROOT, check=True)
        (fresh / "pair.json").write_text(json.dumps(inputs, sort_keys=True) + "\n")
        publish(label, fresh, {"Upgrade.lean", "pair.json"})


def packages():
    # release.py also reads the tables via runpy in an extracted source tree.
    from check import lean_workers

    parents = {second: first for first, second in MIGRATIONS.values()}
    roots = EXAMPLES.keys() - parents.keys()
    if (len(parents) != len(MIGRATIONS) or not parents.keys() <= EXAMPLES.keys()
            or not set(parents.values()) <= roots):
        raise ValueError("expected one independent layout source per upgraded package")

    def build(name):
        run(name, *EXAMPLES[name], parents.get(name))

    WORK.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=lean_workers()) as pool:
        # An existing layout in WORK is usable only after fresh replay and comparison.
        list(pool.map(build, (name for name in EXAMPLES if name in roots)))
        list(pool.map(build, parents))


if __name__ == "__main__":
    packages()
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "prove", EXAMPLES["AutoProduct"][1],
                    "--nondecreasing", "x * y", "--package", WORK / "AutoProduct"], cwd=ROOT, check=True)
    for label, (first, second) in MIGRATIONS.items():
        migration(label, first, second)
