"""Build and migrate Fixed contracts, consuming one zero slot before their tables."""
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up
from test_fixed_pair_certificate import GRANTS

POINTS = (Path(__file__).resolve().parents[1] / "examples/fixed/Points.lean").read_text()


def run(folder, contract, source, *, pairs):
    folder.mkdir()
    earlier = source.replace("  invariant", "  reserve 2\n  invariant")
    later = earlier.replace("  reserve 2", "  state fee : Nat\n  reserve 1").removesuffix("}\n") + """  view currentFee() : uint256 => s.fee
  external setFee(n : uint256) =>
    update s { fee = n }
}
"""
    paths = []
    for name, program in (("old", earlier), ("new", later)):
        path = folder / name / f"{contract}.lean"
        path.parent.mkdir()
        path.write_text(program)
        package = folder / f"{name}-package"
        up.views.run("build", path, package, "native")
        paths.extend((path, package))
    out = folder / "Upgrade.lean"
    up.upgrade(*paths, out, trust="native", keep_behavior=True)
    delivery = out.read_text().split("def Delivery : Prop :=", 1)[1].split("#eval", 1)[0]
    kind, ns = ("pair", "PairHistory") if pairs else ("address", "AddressTail")
    assert delivery.count(ns + ".Reserved ") == 2
    assert f"if {kind}_reserved" in delivery
    assert "Timed.KeepsABI Earlier.abi Later.abi" in delivery
    assert "Later.scalarSlots (migrate a) = Earlier.scalarSlots a" in delivery
    assert "Later.accountBase (migrate a) = Earlier.accountBase a" in delivery
    assert "Earlier.accountBase (projectState b) = Later.accountBase b" in delivery
    assert "Timed.KeepsBehavior projectState" in delivery
    if pairs:
        assert "Earlier.pairBase (projectState b) = Later.pairBase b" in delivery
        assert "PairHistory.Migration previous current" in delivery
        assert "PairHistory.Upgrade " in delivery
    else:
        assert "Timed.AddressMigration previous current" in delivery
        assert "Timed.Continue " in delivery


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        run(Path(tmp) / "single", "Points", POINTS, pairs=False)
        run(Path(tmp) / "pair", "Grants", GRANTS, pairs=True)
