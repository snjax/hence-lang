"""Check declared errors in the joint Fixed upgrade certificate."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_upgrade as up

SOURCE = Path(__file__).resolve().parents[1] / "examples/fixed/SpendingLimit.lean"


def check(folder):
    up.views.build_modules(*up.MODULES, *up.BEHAVIOR, *up.views.MIXED)

    def image(name, source):
        path = folder / (name + ".lean")
        source = source.replace("contract SpendingLimit", "contract " + name)
        path.write_text(source)
        files = up.views.generate_package("build", path, folder / name, "native", source, mixed_built=True)
        return source, name, files

    original = SOURCE.read_text()
    old = image("SpendingLimit", original)
    # An additional, unused declaration must still be part of the public ABI.
    new = image("Reordered", original.replace("  error Zero()\n", "").replace(
        "  error Insufficient", "  error Zero()\n  error Frozen(address)\n  error Insufficient"))
    assert old[2]["runtime.hex"] == new[2]["runtime.hex"]
    good = folder / "Compatible.lean"
    up.certify([old, new], "native", good, keep_behavior=True)
    text = good.read_text()
    assert "Timed.Continue " in text and "ContinueWithPeers" not in text
    assert "compatible.resumeScanned" in text
    claim = "Timed.KeepsErrors (declared_errors EarlierDSL.SpendingLimit) (declared_errors LaterDSL.Reordered)"
    assert claim in text.partition("theorem errorsPreserved")[0]
    assert text.count("abi.jsonWithErrors") == 2
    print("SpendingLimit preserves ABI, behavior and direct histories with additional declared errors", flush=True)

    def reject(left, right, reason):
        bad = folder / "Rejected.lean"
        try:
            up.certify([left, right], "native", bad, keep_abi=True)
        except SystemExit as exc:
            if reason not in str(exc):
                raise
        else:
            raise AssertionError("accepted incompatible error ABI")
        assert not bad.exists() and not bad.with_name(bad.name + ".trust.json").exists()

    # The reverse migration loses Frozen even though no branch emits it.
    reject(new, old, "published error removed or changed")
    changed = image("Changed", original.replace("AboveLimit(uint256)", "AboveLimit(address)")
                    .replace("AboveLimit(n)", "AboveLimit(msg.sender)"))
    reject(old, changed, "published error removed or changed")

    # A matching runtime and a forged ABI cannot hide the declared error.
    abi = [row for row in json.loads(new[2]["abi.json"]) if row.get("name") != "Frozen"]
    reject(old, (*new[:2], new[2] | {"abi.json": json.dumps(abi)}), "ABI differs from the independent")
    print("Rejected removed errors, argument type changes and a forged ABI")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    with TemporaryDirectory() as tmp:
        check(Path(tmp))
