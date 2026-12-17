"""python3 -B scripts/check_atomic_factory.py

Generate both factory histories on pinned Cancun Anvil. Publish and inspect
their CLI certificates in a temporary directory, then falsify a CREATE charge.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase

import lake_build
import verify_atomic_factory as verifier
from bench import toolchain
from test_atomic_receipts import controls
from backend.atomic_factory import build

ROOT = verifier.ROOT
PYTHON = (sys.executable, "-B")


def exercise(folder, files, compact):
    flags = ["--compact"] if compact else []
    label = "Compact" if compact else "Baseline"
    history = folder / f"{label}.json"
    with history.open("xb") as output:
        subprocess.run([*PYTHON, "scripts/test_atomic_factory.py", *flags], cwd=ROOT,
                       check=True, stdout=output)
    report = json.loads(history.read_bytes(), object_pairs_hook=verifier.verify.unique)
    boot, code = build(next(verifier.market.images(files)), compact=compact)
    controls(report, files, boot, code)

    command = [*PYTHON, "scripts/verify_atomic_factory.py", "--trust", "native", *flags]
    proof = folder / f"{label}.lean"
    subprocess.run([*command, history, proof], cwd=ROOT, check=True)
    audit = json.loads(proof.with_suffix(".lean.trust.json").read_bytes())
    test = TestCase()
    test.assertEqual(audit["theorem"], "FormalEVM.Request.delivered")
    test.assertEqual(audit["policy"], "native")
    test.assertEqual(audit["sourceProofSHA256"], hashlib.sha256(proof.read_bytes()).hexdigest())
    test.assertEqual({entry["provider"] for entry in audit["additional"]}, {"native_decide"})
    expected, binding = verifier.request(files, boot, code, report)
    test.assertEqual(proof.read_text(), expected + binding.removeprefix("import Expected\n"))

    if compact:
        # Keep gas == used and all parent fields intact. Only the EVM replay
        # can detect that the child was never forwarded this much gas.
        child = report["calls"]["createOOG"]["children"][0]
        child["gas"] += 1
        child["used"] += 1
        changed = folder / "Changed.json"
        changed.write_text(json.dumps(report))
        rejected = folder / "Rejected.lean"
        result = subprocess.run([*command, changed, rejected], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        test.assertNotEqual(result.returncode, 0)
        test.assertRegex(result.stdout, r"checked net \d+ boot records = true\s+is false")
        test.assertFalse(rejected.exists())
        test.assertFalse(rejected.with_suffix(".lean.trust.json").exists())
        print("Changed CREATE receipt rejected without publishing a certificate or audit")


if __name__ == "__main__":
    toolchain.verify(toolchain.BIN / "anvil", toolchain.TOOLS["anvil"][1])
    os.environ["PATH"] = str(toolchain.BIN) + os.pathsep + os.environ["PATH"]
    subprocess.run([*PYTHON, "scripts/test_atomic_costs.py"], cwd=ROOT, check=True)
    subprocess.run([*PYTHON, "scripts/test_factory_variants.py"], cwd=ROOT, check=True)
    lake_build.build(*verifier.MODULES)
    files = verifier.emit(ROOT / "examples/historical")
    with TemporaryDirectory(dir=ROOT / ".work") as tmp:
        for compact in (False, True):
            exercise(Path(tmp), files, compact)
        subprocess.run([*PYTHON, "scripts/test_fem_factory.py", "--history", Path(tmp) / "Compact.json"],
                       cwd=ROOT, check=True)
