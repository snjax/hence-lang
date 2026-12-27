#!/usr/bin/env python3
"""Build two orders of the same local fixture and certify their share bounds."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

import compiled_corpus as corpus
import core_theorem

ROOT = Path(__file__).resolve().parents[1]
VERSION = "0.8.36"
CHECKS = """import Hence.Theory
open Hence.Core Spec
hence_import Vault from "../Vault.hence"

theorem asset_fixed (v : Life Vault.spec) : v.start.asset = v.now.asset := by auto_hence
theorem share_bound (v : Life Vault.spec) (holder : Address) :
    v.now.sharesOf holder ≤ v.now.totalShares := by auto_hence
"""


def after_transfer(folder):
    # Derive the second fixture from the corpus so ABI and all other methods stay identical.
    source = Path("solidity-0.8/Vault.sol")
    contract = (corpus.FOLDER / "sources" / source).read_text()
    transfer = next(line for line in contract.splitlines(keepends=True) if "require(asset.transferFrom" in line)
    contract = contract.replace(transfer, "")
    quote = contract.index("        shares = ")
    end = contract.index("\n", quote)
    contract = (contract[:quote] + transfer + """        uint256 received = asset.balanceOf(address(this)) - held;
        shares = totalShares == 0 ? received : received * totalShares / held;""" + contract[end:])
    output = folder / "sources" / source
    output.parent.mkdir(parents=True)
    output.write_text(contract)
    saved, corpus.FOLDER = corpus.FOLDER, folder
    try:
        built = corpus.solidity("Vault", VERSION, source.parent, "cancun", False, 200)
        key, files, _ = corpus.files("Vault", built)
    finally:
        corpus.FOLDER = saved
    target = folder / key
    target.mkdir(parents=True)
    for name, text in files.items():
        (target / name).write_text(text)
    return target


def verify(build, folder):
    def lift(*args):
        return subprocess.check_output([sys.executable, "-B", "-m", "backend.lift", *args], cwd=ROOT, text=True)
    project, lifted, package = folder / "project", folder / "work", folder / "package"
    (project / "theorems").mkdir(parents=True)
    spec = project / "Vault.hence"
    draft = lift("draft", build)
    assert "TODO" not in draft and draft.count("  state totalShares:") == 1
    spec.write_text(draft.replace("  state totalShares:", "  invariant sum(sharesOf) == totalShares\n  state totalShares:"))
    # This deliberately open statement must get a checked refutation. It never
    # participates in the proofs for the two separate declarations above.
    candidate = """theorem net_backing (history : Life Vault.spec) (members : Group)
    (only : history.others members = []) :
    (history.now.totalShares : Int) ≤ -history.gain members history.now.asset := by sorry
"""
    (project / "theorems" / "Vault.lean").write_text(CHECKS + candidate)
    lift("lift", build, "-o", lifted)
    lift("link", lifted, spec, "-o", package)
    result = subprocess.run([sys.executable, "-B", "scripts/core_theorem.py", "--json", "--search", "20",
                             project, "--package", package], cwd=ROOT, capture_output=True, text=True, timeout=600)
    if result.returncode != 3 or not result.stdout:
        raise RuntimeError(result.stderr[-500:] + result.stdout[:1100])
    report = json.loads(result.stdout)
    rows = {t["name"]: t for t in report["theorems"]}
    assert {name: row["status"] for name, row in rows.items()} == {
        "asset_fixed": "proved", "share_bound": "proved", "net_backing": "false"
    }, {name: row["status"] for name, row in rows.items()}
    shown = "\n".join(core_theorem.show(report["theorems"], report["errors"], report["contracts"]))
    for theorem in (rows["asset_fixed"], rows["share_bound"]):
        [checked] = theorem["packages"]
        assert theorem["status"] == "proved" and checked["holds"]
        assert {loc["field"] for loc in checked["engraved"]["places"]} == {"asset"}
    fields = checked["engraved"]
    assert shown.count(fields["meaning"]) == report["limits"].count(fields["meaning"]) == 1
    assert shown.count("Vault.asset occupies bytes") == len(fields["places"])
    print(folder.name, "passed", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp)
        verify(corpus.FOLDER / "Vault" / f"solc-{VERSION}-legacy-200", base / "before")
        if corpus.tool(corpus.solidity, VERSION).is_file():
            verify(after_transfer(base), base / "after")
        else:
            print(f"after skipped (solc {VERSION} is missing, see compiled_corpus.py fetch)")
