"""Build and kernel-replay fresh packages from the public compiler front ends."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".work"
EXAMPLES = {
    "AutoReserve": ("auto", "examples/auto/Reserve.fem"),
    "AutoReserveV2": ("auto", "examples/auto/ReserveV2.fem"),
    "AutoDistribution": ("auto", "examples/auto/Distribution.fem"),
    "AutoBooking": ("auto", "examples/auto/Booking.fem"),
    "AutoGuardian": ("auto", "examples/auto/Guardian.fem"),
    "AutoGuardianV2": ("auto", "examples/auto/GuardianV2.fem"),
    "AutoTreasury": ("auto", "examples/auto/Treasury.fem"),
    "AutoTreasuryV2": ("auto", "examples/auto/TreasuryV2.fem"),
    "AutoOwner": ("auto", "examples/auto/Owner.fem"),
    "AutoAuthority": ("auto", "examples/auto/Authority.fem"),
    "AutoRegistration": ("auto", "examples/auto/Registration.fem"),
    "AutoSettlement": ("auto", "examples/auto/Settlement.fem"),
    "AutoPayout": ("auto", "examples/auto/Payout.fem"),
    "AutoProduct": ("auto", "examples/auto/Product.fem"),
    "AutoAllocation": ("auto", "examples/auto/Allocation.fem"),
    "CheckedNextD": ("checked", "examples/checked/NextD.fem"),
    "SolverInvariant": ("solver", "examples/checked/solvers/Invariant.fem"),
    "PreparedReserve": ("prepared", "examples/checked/prepared/Reserve.fem"),
    "UpdatePair": ("update", "examples/checked/update/Pair.fem"),
    "UpdatePoolView": ("update", "examples/checked/update/PoolView.fem"),
    "PipelineQuote": ("pipeline", "examples/checked/pipeline/Quote.fem"),
    "LedgerSplit": ("ledger", "examples/ledgers/Split.fem"),
    "LedgerCredits": ("ledger", "examples/ledgers/Credits.fem"),
    "LedgerRestricted": ("ledger", "examples/ledgers/Restricted.fem"),
    "LedgerLiquidity": ("ledger", "examples/historical/LiquidityToken.fem"),
}
MIGRATIONS = {
    "AutoReserveUpgrade": ("AutoReserve", "AutoReserveV2"),
    "AutoGuardianUpgrade": ("AutoGuardian", "AutoGuardianV2"),
    "AutoTreasuryUpgrade": ("AutoTreasury", "AutoTreasuryV2"),
}
PROOFS = {
    "auto": ("AutoProof.lean", "FormalEVM.Generated.verified"),
    "ledger": ("LedgerBundle.lean", "LedgerBundle.delivered"),
    "checked": ("Certificate.lean", "FormalEVM.Certificate.certified"),
    "update": ("Certificate.lean", "FormalEVM.Certificate.certified"),
    "pipeline": ("Certificate.lean", "FormalEVM.Certificate.certified"),
    "prepared": ("Certificate.lean", "FormalEVM.Certificate.certified"),
    "solver": ("Certificate.lean", "FormalEVM.Certificate.certified"),
}


def files(profile):
    common = {"creation.hex", "runtime.hex", "abi.json", "plan.json", PROOFS[profile][0]}
    if profile in ("solver", "checked", "prepared", "pipeline", "update"):
        return common | {"meter.json"}
    return common | {"source.fem", "manifest.json"}


def run(label, profile, src):
    with TemporaryDirectory(dir=WORK) as tmp:
        fresh = Path(tmp) / label
        if profile == "solver":
            args = ["scripts/checked.py", src, "--solver", "--controls", "--out", fresh]
        else:
            args = ["scripts/fem.py", "build", src, fresh, "--engine", profile]
        if label == "UpdatePoolView":
            args.extend(["--layout", Path(src).with_suffix(".layout.json")])
        for first, second in MIGRATIONS.values():
            if label == second:
                args.extend(["--layout-from", WORK / first])
        subprocess.run([sys.executable, "-B", *args], cwd=ROOT, check=True)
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
            args = ["scripts/fem.py", "upgrade", EXAMPLES[first][1], WORK / first,
                    EXAMPLES[second][1], WORK / second]
        subprocess.run([sys.executable, "-B", *args, "--out", fresh / "Upgrade.lean"],
                       cwd=ROOT, check=True)
        (fresh / "pair.json").write_text(json.dumps(inputs, sort_keys=True) + "\n")
        publish(label, fresh, {"Upgrade.lean", "pair.json"})


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    for name, (engine, source) in EXAMPLES.items():
        run(name, engine, source)
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "prove", EXAMPLES["AutoProduct"][1],
                    "--nondecreasing", "x * y", "--package", WORK / "AutoProduct"], cwd=ROOT, check=True)
    for label, (first, second) in MIGRATIONS.items():
        migration(label, first, second)
