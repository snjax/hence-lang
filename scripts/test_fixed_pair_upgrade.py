"""Add a getter to Grants while retaining its pair table and published behavior."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_upgrade as up
from test_fixed_pair_certificate import GRANTS

ROOT = Path(__file__).resolve().parents[1]
LATER = GRANTS.removesuffix("}\n") + """  view allowance(owner : address, spender : address) : uint256 => s.limits owner spender
}
"""


def rejected(program, *reasons):
    try:
        up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=program)
    except RuntimeError as exc:
        errors = str(exc)
        if errors.count("error: ") != len(reasons) or any(
                errors.count("error: " + reason) != 1 for reason in reasons):
            raise
    else:
        raise AssertionError(f"accepted incompatible upgrade: {reasons}")


def mutations(expected):
    # Isolate the later DSL. Keep both layouts and the ABI proof in scope,
    # without replaying a bytecode certificate for a different model.
    model = LATER[LATER.index("contract Grants "):]
    assert expected.count(model) == 1
    renamed = expected.replace(model, model.replace("limits", "permits"))
    rejected(renamed, "slot 1 must retain field limits, found permits",
             "slot 1 must retain field permits, found limits")

    # A reversed grant changes the state for distinct accounts. It must
    # typecheck and pass ABI preservation before behavior checking fails.
    reversed_keys = model.replace("limits[msg.sender, spender]", "limits[spender, msg.sender]")
    assert reversed_keys != model
    _, _, proof, _ = up.behavior("EarlierDSL.Grants", "LaterDSL.Grants", address=True, pairs=True)
    rejected(expected.replace(model, reversed_keys) + f"""
namespace Hence.FixedUpgrade
open EVM IR.Auto IR.Auto.Batch DSL.Fixed Request
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
{up.ABI_PROOF}
{proof}
end Hence.FixedUpgrade
""", "could not preserve the behavior of a published method")
    print("Rejected a renamed table and an ABI-compatible reversal of the approve keys.")


def run(folder, packages=None):
    old, new = (folder / name / "Grants.lean" for name in ("old", "new"))
    for path, text in ((old, GRANTS), (new, LATER)):
        path.parent.mkdir()
        path.write_text(text)
    if packages is None:
        first, second = folder / "first", folder / "second"
        up.views.run("build", old, first, "native")
        up.views.run("build", new, second, "native")
    else:
        first, second = (path.resolve(strict=True) for path in packages)

    out = folder / "Upgrade.lean"
    scope = folder / "requests.json"
    # The old code only recognizes approve. The replacement adds access
    # to a different key via allowance. Verify the union once.
    sender = "0x" + format(41, "040x")
    scope.write_text(json.dumps([
        {"from": sender, "data": f"0x095ea7b3{42:064x}{7:064x}"},
        {"from": sender, "data": f"0xdd62ed3e{11:064x}{22:064x}"},
    ]))
    subprocess.run([sys.executable, "-B", "scripts/hence_alpha.py", "upgrade", old, first, new, second,
                    "--engine", "fixed", "--trust", "native", "--keep-behavior",
                    "--pair-scope", scope, "--out", out], cwd=ROOT, check=True)
    for package, names in ((first, {"approve"}), (second, {"approve", "allowance"})):
        abi = json.loads((package / "abi.json").read_text())
        assert {entry["name"] for entry in abi if entry["type"] == "function"} == names

    audit = json.loads(out.with_suffix(".lean.trust.json").read_text())
    assert audit["policy"] == "native" and audit["theorem"] == "Hence.Request.delivered"
    assert audit["sourceProofSHA256"] == hashlib.sha256(out.read_bytes()).hexdigest()
    assert any(row["name"].startswith("Hence.FixedUpgrade.covered.") for row in audit["additional"])
    expected, end, _ = out.read_text().partition("\nend Hence.Request\n")
    assert end
    delivery = expected.split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert delivery.count("PairCertificate ") == 2
    assert delivery.count("PairHistory.Total ") == 2
    for version, package in (("Earlier", first), ("Later", second)):
        runtime = list(bytes.fromhex((package / "runtime.hex").read_text()))
        assert (f"IR.FixedEntry.TailIndependent {runtime} "
                f"(_root_.{version}DSL.Grants.methods.map DSL.Fixed.Endpoint.header)") in delivery
        assert any(row["name"].startswith(f"Hence.{version}.tails.") for row in audit["additional"])
    assert "pE.allowSuffix = false" in delivery and "pL.allowSuffix = false" in delivery
    assert "Timed.KeepsABI Earlier.abi Later.abi" in delivery
    assert "Timed.KeepsBehavior projectState" in delivery
    assert "projectState (migrate a) = a" in delivery
    assert "Earlier.slots (projectState b) = Later.slots b" in delivery
    assert "Earlier.pairBase (projectState b) = Later.pairBase b" in delivery
    assert "PairHistory.Migration previous current" in delivery
    assert "PairHistory.Continue" in delivery
    assert "PairHistory.Upgrade " in delivery
    assert "Earlier.events _root_.EarlierDSL.Grants.methods gsE readsE writesE migrate " in delivery
    assert "Later.slots Later.pairBase Later.condition routerL Later.events _root_.LaterDSL.Grants.methods" in delivery
    assert "PairScope.Both _root_.EarlierDSL.Grants.methods readsE writesE " \
           "_root_.LaterDSL.Grants.methods readsL writesL scopeInputs" in delivery
    up.views.fixed._lake("env", "lean", "--trust=0", "--stdin", source=expected + end + """
namespace Hence.Request
open IR.Auto.Batch
example : PairScope.shared EarlierDSL.Grants.methods [] [0]
    LaterDSL.Grants.methods [1] [0] scopeInputs = [(41,42), (41,42), (11,22)] := by
  native_decide
end Hence.Request
""")
    mutations(expected + end)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, nargs=2, metavar=("FIRST", "SECOND"),
                        help="reuse existing packages for the two Grants sources and reverify both")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.packages)
