"""Build and migrate a pair contract, consuming one zero slot before both tables."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up
from test_fixed_pair_certificate import GRANTS

EARLIER = GRANTS.replace("  invariant", "  reserve 2\n  invariant")
LATER = EARLIER.replace("  reserve 2", "  state fee : Nat\n  reserve 1").removesuffix("}\n") + """  view currentFee() : uint256 => s.fee
  external setFee(n : uint256) =>
    update s { fee = n }
}
"""


def run(folder):
    paths = []
    for name, program in (("old", EARLIER), ("new", LATER)):
        path = folder / name / "Grants.lean"
        path.parent.mkdir()
        path.write_text(program)
        package = folder / f"{name}-package"
        up.views.run("build", path, package, "native")
        paths.extend((path, package))
    out = folder / "Upgrade.lean"
    up.upgrade(*paths, out, trust="native", keep_behavior=True)
    delivery = out.read_text().split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    assert delivery.count("PairHistory.Reserved ") == 2
    assert "Later.scalarSlots (migrate a) = Earlier.scalarSlots a" in delivery
    assert "Later.accountBase (migrate a) = Earlier.accountBase a" in delivery
    assert "Earlier.accountBase (projectState b) = Later.accountBase b" in delivery
    assert "Earlier.pairBase (projectState b) = Later.pairBase b" in delivery
    assert "Timed.KeepsBehavior projectState" in delivery
    assert "PairHistory.Migration previous current" in delivery
    assert "PairHistory.Upgrade " in delivery


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
