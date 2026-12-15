"""Exercise the linked Fixed receipt and reject an ABI mismatch with identical selector."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import fixed_link
import fixed_views

BASE = fixed_views.fixed.ROOT / "examples/fixed"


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
    fixed_link.link(client, folder / client.stem, good, folder / good.stem, out, trust=trust)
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
