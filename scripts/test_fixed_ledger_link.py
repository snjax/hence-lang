"""Rebuild both sides and check balance semantics, including an ABI-identical counterexample."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_ledger_link as joint
import fixed_views as views
import ledger
from verify_fixed import ROOT, run as lake


CLIENT = """import FormalEVM.DSL.Fixed.Contract
import FormalEVM.DSL.Fixed.Read
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Units (s, msg) {
  state ledger : address
  state cached : Nat
  constructor(book : address) => return {ledger := book}
  view stored() : uint256 => s.cached
  view balance(owner : address) : uint256 => readWord s.ledger "creditsOf" [owner]
  external sync() => do
    let amount ← readWord s.ledger "balanceOf" [msg.sender]
    update s { cached = amount }
}
"""


def provider(source, parsed):
    plan, runtime = ledger.assemble(parsed)
    return source.read_bytes(), plan, ledger.creation(plan, runtime), runtime


def run(folder, prebuilt=False):
    if not prebuilt:
        views.build_modules(*views.MIXED, *joint.MODULES, "Proof.Ledger.Json")
    client = folder / "Units.lean"
    client.write_text(CLIENT)
    files = views.generate_package("build", client, folder / "client", "native", CLIENT, mixed_built=True)
    item = CLIENT, client.stem, files
    calls = json.loads(files["assumptions.json"])["staticcalls"]
    assert [(call["method"], call["args"]) for call in calls] == [
        ("creditsOf", ["arg0"]), ("balanceOf", ["sender"])]

    source = ROOT / "examples/ledgers/Credits.fem"
    other = folder / "Ratio.fem"
    other.write_text(source.read_text().replace(
        "creditsOf(owner: Provider) = owner.units", "creditsOf(owner: Provider) = owner.units / 2"))
    rows = lake(ROOT, "env", "lean", "--run", "scripts/Ledger.lean", source, other)
    original, ratio = map(json.loads, rows.splitlines())
    assert original["abi"] == ratio["abi"]
    assert original["methods"] != ratio["methods"]

    proof, audit = joint.replay(item, provider(source, original), "native")
    assert "Remote.TotalImage.scanned" in proof
    for clause in ("Timed.TotalWithCatalog", "Proof.Ledger.Package", "LedgerPeer.Effects",
                   "Remote.Local.Serves", "FixedPeers", "Interfaces"):
        assert clause in proof.split("theorem uses", 1)[0], clause
    assert audit["policy"] == "native"
    assert {a["name"].split(".")[1] for a in audit["additional"]} == {"Client", "LedgerLink"}
    print("Verified balance reads by ABI argument and sender")

    try:
        joint.replay(item, provider(other, ratio), "native")
    except SystemExit as exc:
        if "LedgerPeer.supports scheme requests = true" not in str(exc) or "is false" not in str(exc):
            raise
    else:
        raise AssertionError("accepted half balances as exact balances")
    print("Rejected ABI-identical creditsOf(address) returning half of the balance")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prebuilt", action="store_true", help="reuse already built engine modules")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.prebuilt)
