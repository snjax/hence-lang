"""Exercise the linked Fixed receipt and reject an ABI mismatch with identical selector."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import fixed_link
import fixed_views

BASE = fixed_views.fixed.ROOT / "examples/fixed"


def late_change(client, good, folder, checked, trust):
    # Replay scheduling must not open a window for publishing stale receipts.
    # Reuse the results of this test's real checks to exercise the final gate.
    victim = folder / good.stem / ("trust.json" if trust else "runtime.hex")
    original = victim.read_bytes()
    bad = folder / "Stale.lean"

    def changed(*_):
        victim.write_bytes(original + b" ")
        return "unpublished", None

    def regenerated(_action, path, *_args, **_kwargs):
        return {k: v for k, v in checked[path][2].items() if k != "trust.json"}

    def audit(files, policy):
        if policy is not None:
            path = client if "assumptions.json" in files else good
            return json.loads(checked[path][2]["trust.json"])

    with patch.object(fixed_views, "generate_package", regenerated), \
            patch.object(fixed_views, "replay", audit), \
            patch.object(fixed_link, "_replay_link", changed):
        try:
            fixed_link.link(client, folder / client.stem, good, folder / good.stem, bad, trust=trust)
        except ValueError as exc:
            if f"{victim.name} differs from replay" not in str(exc):
                raise
        else:
            raise AssertionError("published a linked proof after a package changed")
        finally:
            victim.write_bytes(original)
    assert not bad.exists() and not bad.with_suffix(".lean.trust.json").exists()


def exchanged_image(path, package, trust):
    """A candidate can change after the verifier has started elaborating it."""
    generate = fixed_views.generate_package
    image = package / "runtime.hex"
    original = image.read_bytes()

    def restore(*args, **kwargs):
        image.write_bytes(original)
        return generate(*args, **kwargs)

    image.write_bytes((b"00" if original[:2] != b"00" else b"ff") + original[2:])
    with patch.object(fixed_views, "workers", return_value=2), \
            patch.object(fixed_views, "generate_package", restore):
        try:
            fixed_views.run("verify", path, package, trust)
        except ValueError as exc:
            if "candidate differs" not in str(exc):
                raise
        else:
            raise AssertionError("checked a different image than the one originally read")
        finally:
            image.write_bytes(original)


def run(folder, trust):
    client = BASE / "CountCache.lean"
    good = BASE / "Count.lean"
    wrong = folder / "Different.lean"
    wrong.write_text("""import FormalEVM.DSL.Fixed.Contract
open FormalEVM DSL.Fixed DSL.Fixed.Concise

contract Different (s, _msg) {
  state total : Nat
  invariant s.total < 2^160
  view count() : address => s.total
  external replace(n : address) => update s { total = n }
}
""")
    checked = {}
    for path in (client, good, wrong):
        files = fixed_views.run("build", path, folder / path.stem, trust)
        checked[path] = path.read_text(), path.stem, files

    def count(path):
        return next(e for e in json.loads(checked[path][2]["abi.json"]) if e.get("name") == "count")

    assert count(good)["inputs"] == count(wrong)["inputs"] == []
    assert count(good)["outputs"] != count(wrong)["outputs"]
    out = folder / "Linked.lean"
    with patch.object(fixed_views.fixed, "_lake", wraps=fixed_views.fixed._lake) as lake, \
            patch.object(fixed_link.auto_trust, "check", wraps=fixed_link.auto_trust.check) as checks:
        fixed_link.link(client, folder / client.stem, good, folder / good.stem, out, trust=trust)
    assert sum(call.args[0] == "build" for call in lake.call_args_list) == 1
    assert sorted(call.args[5] for call in checks.call_args_list) == sorted([
        ("FixedRequest",), ("FixedRequest",), (*fixed_link.VERSIONS, "FixedLink")])
    assert all(call.args[4] == trust for call in checks.call_args_list)
    assert len({call.args[1] for call in checks.call_args_list}) == 3
    late_change(client, good, folder, checked, trust)
    exchanged_image(good, folder / good.stem, trust)
    text = out.read_text().split("theorem uses", 1)[0]
    for clause in ("Timed.TotalWithCatalog", "Batch.Local.GetterValues", "Surface.Projection",
                   "Surface.Represents", "Remote.Local.Serves"):
        assert clause in text
    if trust:
        report = json.loads(out.with_suffix(".lean.trust.json").read_text())
        assert report["policy"] == trust
        assert {x["name"].split(".")[1] for x in report["additional"]} == {
            "Client", "Provider", "FixedLink"}
    bad = folder / "Bad.lean"
    try:
        fixed_link.certify([checked[client], checked[wrong]], trust, bad)
    except SystemExit as exc:
        if "Certificate.lean" not in str(exc) or "false" not in str(exc):
            raise
    else:
        raise AssertionError("accepted a different getter return type")
    assert not bad.exists() and not bad.with_suffix(".lean.trust.json").exists()
    print("Lean rejected count() returning address instead of uint256")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trust", choices=["native", "z3", "cvc5"])
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.trust)
