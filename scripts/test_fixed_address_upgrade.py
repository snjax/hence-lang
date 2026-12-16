"""An upgrade may add getters while retaining the entire address book and behavior."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_upgrade as up

ROOT = Path(__file__).resolve().parents[1]
VAULT = ROOT / "examples/fixed/AssetVault.lean"


def rejected(program, reason, count=1):
    try:
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)
    except RuntimeError as e:
        if str(e).count("error: " + reason) != count or str(e).count("error: ") != count:
            raise
    else:
        raise AssertionError("accepted incompatible upgrade: " + reason)


def mutations(expected):
    # Change only the second DSL in Expected. No bytecode proof is reused.
    before, separator, later = expected.partition("namespace LaterDSL")
    assert separator

    def change(original, replacement):
        assert later.count(original) == 1
        return before + separator + later.replace(original, replacement)

    changed = change("Asset.transfer(msg.sender, n)", "Asset.transfer(msg.self, n)")
    _, _, proof, _ = up.behavior("EarlierDSL.AssetVault", "LaterDSL.AssetVault", address=True)
    # The ABI proof must still succeed. Only the request to Asset.transfer differs.
    rejected(changed + f"""
namespace FormalEVM.FixedUpgrade
open EVM IR.Auto IR.Auto.Batch DSL.Fixed Request
{up.ABI_PROOF}
{proof}
end FormalEVM.FixedUpgrade
""", "could not preserve the behavior of a published method")

    shifted = change("state balances : Nat[address]", "state extra : Nat\n  state balances : Nat[address]")
    # Both the migration and its inverse must refuse a shifted prefix.
    rejected(shifted, "the address book must retain the same scalar prefix length", count=2)
    print("Refused a changed transfer recipient with preserved ABI and a shifted address book")


def run(folder):
    old = folder / VAULT.name
    lines = VAULT.read_text().splitlines(keepends=True)
    assert sum(line.startswith("  view ") for line in lines) == 2
    old.write_text("".join(line for line in lines if not line.startswith("  view ")))

    items = []
    for source, directory, names in (
        (old, "first", {"mint", "burn"}),
        (VAULT, "second", {"mint", "burn", "balanceOf", "totalSupply"}),
    ):
        files = up.views.run("build", source, folder / directory, "native")
        assert {x["name"] for x in json.loads(files["abi.json"]) if x["type"] == "function"} == names
        items.append((source.read_text(), source.stem, files))

    out = folder / "Upgrade.lean"
    subprocess.run([sys.executable, "-B", "scripts/fem.py", "upgrade", old, folder / "first",
                    VAULT, folder / "second", "--engine", "fixed", "--trust", "native",
                    "--keep-behavior", "--out", out], cwd=ROOT, check=True)
    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert audit["policy"] == "native" and audit["theorem"] == "FormalEVM.Request.delivered"
    assert audit["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    _, expected, _, _ = up.assemble(items, "native", keep_behavior=True)
    assert out.read_text().startswith(expected)
    delivery = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert "Timed.KeepsABI Earlier.abi Later.abi" in delivery
    assert "Timed.KeepsBehavior projectState" in delivery
    assert "Earlier.slots (projectState b) = Later.slots b" in delivery
    assert "Timed.AddressMigration previous current" in delivery
    assert "Timed.ContinueWithPeers" in delivery
    mutations(expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
