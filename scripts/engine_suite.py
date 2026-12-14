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
    "LedgerLiquidity": ("ledger", "examples/historical/LiquidityToken.fem"),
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
    path = WORK / label
    with TemporaryDirectory(dir=WORK) as tmp:
        fresh = Path(tmp) / label
        if profile == "solver":
            args = ["scripts/checked.py", src, "--solver", "--controls", "--out", fresh]
        else:
            args = ["scripts/fem.py", "build", src, fresh, "--engine", profile]
        if label == "UpdatePoolView":
            args.extend(["--layout", Path(src).with_suffix(".layout.json")])
        if label == "AutoReserveV2":
            args.extend(["--layout-from", WORK / "AutoReserve"])
        subprocess.run([sys.executable, "-B", *args], cwd=ROOT, check=True)
        expected = files(profile)
        if {p.name for p in fresh.iterdir()} != expected:
            raise ValueError(f"unexpected {profile} contents")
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


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    for name, (engine, source) in EXAMPLES.items():
        run(name, engine, source)
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "prove", EXAMPLES["AutoProduct"][1],
                    "--nondecreasing", "x * y", "--package", WORK / "AutoProduct"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "upgrade", EXAMPLES["AutoReserve"][1],
                    WORK / "AutoReserve", EXAMPLES["AutoReserveV2"][1], WORK / "AutoReserveV2"],
                   cwd=ROOT, check=True)
