"""Check model-only, linked history and replacement certificates with native + SMT."""
from collections import Counter
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from auto_upgrade import upgrade
from property_proof import prove


def facts(path, required):
    report = json.loads(path.with_name(path.name + ".trust.json").read_bytes())
    if (report["sourceProofSHA256"] != hashlib.sha256(path.read_bytes()).hexdigest()
            or report["policy"] != required):
        raise ValueError(f"trust report does not cover {path.name} with {required}")
    counts = Counter(row["provider"] for row in report["additional"])
    if set(counts) != {"native_decide", required}:
        raise ValueError(f"unexpected dependencies of {path.name}: {counts}")
    return [row for row in report["additional"] if row["provider"] == required]


def rejected(fn, path):
    try:
        fn()
    except SystemExit as ex:
        if "did not establish unsat (exit 0): sat" not in str(ex):
            raise
        if path.exists() or path.with_name(path.name + ".trust.json").exists():
            raise ValueError("failed proof published output")
        return
    raise ValueError("false goal passed")


def histories(tmp, solver):
    src = tmp / "Peak.hence"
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
    if "Hence.IR" in model.read_text() or model.read_text().count("intro guards h") != 3:
        raise ValueError("expected three model-only branches")
    tasks = facts(model, solver)
    if len(tasks) != 1:
        raise ValueError("expected one solver call for Peak")
    bad = tmp / "Drop.lean"
    rejected(lambda: prove(raw.replace(b"high <= n", b"high < 100"), query, bad, trust=solver), bad)
    package = auto.build(src, tmp / "Peak", trust=solver)
    linked = tmp / "Run.lean"
    prove(raw, query, linked, package, trust=solver)
    if [x["query"] for x in tasks] != [x["query"] for x in facts(linked, solver)]:
        raise ValueError("history changed the model's solver query")
    if model.read_bytes() != linked.read_bytes():
        raise ValueError("history used a different model proof")
    return {"policy": solver, "query": query.decode(), "order": "nondecreasing",
            "package": package.name, "model": model.name, "history": linked.name}


def replacements(tmp, solver):
    before = tmp / "Bounds.hence"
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
    with TemporaryDirectory(dir=tmp) as controls:
        return check_bounds(tmp, before, first, solver, Path(controls))


def check_bounds(tmp, before, first, solver, controls):
    for bound in (2499, 2500):
        dest = tmp if bound == 2500 else controls
        after = dest / f"After{bound}.hence"
        after.write_text(f"""contract After{bound} {{
  state x, y, fee: Nat
  invariant x * y <= {bound}
  invariant fee == 0
  external view current() = x
}}""")
        second = auto.build(after, dest / f"After{bound}", pinned=auto.previous(first), trust=solver)
        path = after.with_suffix(".lean")
        if bound == 2500:
            upgrade(before, first, after, second, path, trust=solver)
            if not any("AutoUpgrade.compatible." in f["name"] for f in facts(path, solver)):
                raise ValueError("missing storage compatibility query")
            return {"policy": solver, "before": first.name, "after": second.name,
                    "proof": path.name, "scope": "in-place storage compatibility"}
        else:
            rejected(lambda: upgrade(before, first, after, second, path, trust=solver), path)
