"""Check the concise accounts profile, including exact ABI, image and source policy."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def check(action, source, folder, error=None, *, stage=None, options=()):
    cmd = [sys.executable, "-B", "scripts/hence_alpha.py", action, source, folder, "--engine", "accounts", *options]
    run = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    log = run.stdout + run.stderr
    if error is None:
        assert run.returncode == 0 and "kernel replay" in log, log
    else:
        assert run.returncode, log
        if action == "build":
            # Lean can report cascading failures. Check the first diagnostic,
            # including the obligation when its type spans several lines.
            prefix, marker, detail = log.partition(": error: ")
            assert marker and f"{stage}:" in prefix.splitlines()[-1], log
            assert error in detail.partition(": error: ")[0], log
            assert not folder.exists()
        else:
            assert error in log, log


def exercise(folder):
    path = folder / "Shares.lean"
    text = (ROOT / "examples/fixed/Shares.lean").read_text()
    source = text.replace("total", "issued").replace("balance", "units")
    # Rotate the total-first declarations independently of the backend
    # order, including the burn where the balance must still be tested first.
    for op in ("+=", "-="):
        source = source.replace(f"units[msg.sender] {op} n, issued {op} n",
                                f"issued {op} n, units[msg.sender] {op} n")
    source = source.replace("units[msg.sender] -= n, units[dst] += n",
                            "units[dst] += n, units[msg.sender] -= n")
    path.write_text(source)
    package = folder / "checked"
    check("build", path, package)
    check("verify", path, package)
    methods = json.loads((package / "abi.json").read_text())
    assert [row["name"] for row in methods] == ["issuedSupply", "unitsOf", "joinPool", "leavePool", "send"]
    assert "Accounts.Checked columns" in (package / "Expected.lean").read_text()
    assert "theorem delivered : Checked" in (package / "Request.lean").read_text()
    compact = folder / "compact"
    check("build", path, compact, options=("--expected-calls", "100", "--call-weight", "send=8"))
    check("verify", path, compact)
    assert len((compact / "runtime.hex").read_text()) < len((package / "runtime.hex").read_text())
    assert (compact / "abi.json").read_bytes() == (package / "abi.json").read_bytes()
    print("The renamed fields, ABI and reordered account dispatch replayed.")
    for file in ("runtime.hex", "creation.hex", "Expected.lean", "Certificate.lean", "Request.lean", "abi.json"):
        item = package / file
        before = item.read_bytes()
        item.write_bytes(before + b"00")
        check("verify", path, package, f"accounts package differs from local compilation at {file}")
        item.write_bytes(before)
    print("Rejected changes in code, certificate and ABI.")
    for before, after, stage, failure in (
        ("state issued : UInt", "state issued, extra : UInt", "<stdin>", "duplicate UInt field"),
        ("UInt[address]", "UInt[uint256]", "<stdin>", "expected UInt[address] for an indexed state field"),
        ("units[msg.sender] += n", "units[msg.sender] += n, units[msg.sender] += n",
         "<stdin>", "duplicate assignment in a simultaneous update"),
        # Opposite deltas are a self-transfer. Combining it with supply
        # growth is unsupported by the accounts profile at inference.
        ("units[msg.sender] += n", "units[msg.sender] += n, units[msg.sender] -= n",
         "<stdin>", "expected checked arithmetic, got transferUnits"),
        ("units[dst] += n", "units[dst] += 1", "<stdin>", "both balance changes must use the same amount"),
        ("units[dst] += n", "units[msg.sender] += n", "Certificate.lean", 'replay failed for method "send"'),
        ("sumsTo s.units s.issued", "s.issued = 0", "Request.lean", "invariantOfSource s"),
        ("issued -= n", "issued += n", "Certificate.lean", "omega could not prove the goal"),
    ):
        assert source.count(before) == 1, before
        path.write_text(source.replace(before, after))
        check("build", path, folder / "rejected", failure, stage=stage)
    print("Rejected unsupported storage, duplicate updates, a false source invariant and an inconsistent delta.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        exercise(Path(tmp))
