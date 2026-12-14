"""Check model-only, linked history and replacement certificates with native + SMT."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from auto_upgrade import upgrade
from property_proof import WORK, prove


def facts(path, required):
    report = json.loads(path.with_name(path.name + ".trust.json").read_bytes())
    assert report["sourceProofSHA256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    counts = Counter(row["provider"] for row in report["additional"])
    assert set(counts) == {"native_decide", required}, counts
    return [row for row in report["additional"] if row["provider"] == required]


def rejected(fn, path):
    try:
        fn()
    except SystemExit as ex:
        if "did not establish unsat (exit 0): sat" not in str(ex):
            raise
        assert not path.exists() and not path.with_name(path.name + ".trust.json").exists()
        return
    raise AssertionError("false goal passed")


def histories(tmp, solver):
    src = tmp / "Peak.fem"
    src.write_text("""contract Peak {
  state high: Nat
  external record(n: Nat, active: bool) {
    if active == true {
      require n <= 5000
      if high <= n { high = n }
    }
  }
}""")
    query = b"high * high"
    raw = src.read_bytes()
    model = tmp / "Peak.lean"
    prove(raw, query, model, trust=solver)
    assert "FormalEVM.IR" not in model.read_text()
    assert model.read_text().count("intro guards h") == 3
    tasks = facts(model, solver)
    assert len(tasks) == 1
    bad = tmp / "Drop.lean"
    rejected(lambda: prove(raw.replace(b"high <= n", b"high < 100"), query, bad, trust=solver), bad)
    package = auto.build(src, tmp / "Peak", trust=solver)
    linked = tmp / "Run.lean"
    prove(raw, query, linked, package, trust=solver)
    assert [x["query"] for x in tasks] == [x["query"] for x in facts(linked, solver)]


def replacements(tmp, solver):
    before = tmp / "Bounds.fem"
    before.write_text("""contract Bounds {
  state x, y: Nat
  invariant x + y <= 100
  external set(a: Nat, b: Nat) {
    require a <= 100
    require b <= 100 - a
    x = a
    y = b
  }
}""")
    first = auto.build(before, tmp / "Bounds", trust=solver)
    for bound in (2500, 2499):
        after = tmp / f"After{bound}.fem"
        after.write_text(f"""contract After{bound} {{
  state x, y, fee: Nat
  invariant x * y <= {bound}
  invariant fee == 0
  external view current() = x
}}""")
        second = auto.build(after, tmp / f"After{bound}", pinned=auto.previous(first), trust=solver)
        path = after.with_suffix(".lean")
        if bound == 2500:
            upgrade(before, first, after, second, path, trust=solver)
            assert any("AutoUpgrade.compatible." in f["name"] for f in facts(path, solver))
        else:
            rejected(lambda: upgrade(before, first, after, second, path, trust=solver), path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=("z3", "cvc5"), required=True)
    parser.add_argument("--only", choices=("histories", "replacements"))
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as folder:
        if args.only != "replacements":
            histories(Path(folder), args.solver)
        if args.only != "histories":
            replacements(Path(folder), args.solver)
