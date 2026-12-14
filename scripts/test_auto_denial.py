"""Replay implicit-debit failures, including a deliberately mismatched slot."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import auto
from auto_proof import generate
from inventory_boot import creation
from verify_auto import ROOT, WORK, checked_image, parse
from verify_fixed import ALLOWED

SINGLE = b"""
contract Two {
  state a, b: Nat
  invariant a + b <= 10000
  external spendB(y: Nat) { b -= y }
}
"""
BOTH = SINGLE.replace(b"  external spendB", b"  external spendA(y: Nat) { a -= y }\n  external spendB")


def trial(folder, raw, suffix, *, change=None, invalid=False):
    folder.mkdir()
    data = parse(raw)
    auto.prepare(folder, raw, data)
    img = checked_image(folder, data)
    arm = bytes.fromhex(suffix + "5b5f5ffd")
    assert img.runtime.count(arm) == 1, img.runtime.hex()
    if change:
        img.runtime = img.runtime.replace(arm, bytes.fromhex(change + "5b5f5ffd"))
    # Update the boot image as well. A stale literal would test the wrong theorem.
    init = creation(dict(slots=list(img.slots), initial=[]), img.slots, img.runtime, reject=img.reject)
    proof = folder / "AutoProof.lean"
    proof.write_text("\n".join(generate(raw, data, img, init)) + "\n")
    result = subprocess.run(["lake", "env", "lean", "--trust=0", str(proof)],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    report = result.stdout.strip()
    if invalid:
        assert result.returncode == 1 and "warmFailure" in report and "rfl" in report, report
    else:
        assert not result.returncode, report
        assert report.startswith("'FormalEVM.Generated.verified' depends on axioms: ["), report
        assert set(report.split("[")[1].removesuffix("]").split(", ")) <= ALLOWED, report
    print(folder.name, "rejected by Lean" if invalid else "verified", flush=True)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        trial(base / "warm", SINGLE, "5b600155")
        trial(base / "wrong-slot", SINGLE, "5b600155", change="5b600055", invalid=True)
        trial(base / "discarded-log", BOTH, "5b5f5fa0")
        trial(base / "legacy", BOTH, "5b5f5fa0", change="5b5f5f55")
