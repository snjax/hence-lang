"""Exercise actual creation and entry bytes, including strict rejection controls."""
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import auto
import auto_cover as cover
from verify_fixed import ROOT, run
from verify_inventory import WORK


def expect(error, message, f, *args):
    try:
        f(*args)
    except error as exc:
        if message in str(exc):
            return
        raise
    raise AssertionError(message)


def check(folder, name, data, linked):
    raw = (ROOT / f"examples/auto/{name}.hence").read_bytes()
    package = folder / name
    package.mkdir()
    auto.prepare(package, raw, data)
    init, rt = [bytes.fromhex((package / (k + ".hex")).read_text().strip()[2:])
                for k in ("creation", "runtime")]
    d = data["ast"]["contract"]
    witness = cover.propose(raw, init, rt, d)
    _, _, rows = cover.checked(data, witness)
    assert len(rows) == len(d["methods"])
    if name == "LoanBook":
        repayment = witness["paths"]["repay"]
        assert [x[0] for x in repayment] == ["pledge", "draw", "repay"]
        assert all(x[2][0] > 0 for x in repayment)
    if name == "CreditLines":
        authorize, draw = witness["paths"]["draw"]
        assert authorize[1] != draw[1] == authorize[2][0]
    if name == "Authority":
        validate_paths(witness, data)
        deny_changes(raw, init, rt, data, witness)
        # A sampling failure is not a proof of impossibility.
        dead = raw.replace(b"require approved == true", b"require approved == true\n    require approved == false")
        path = folder / "dead.hence"
        path.write_bytes(dead)
        edited = json.loads(run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", str(path)))
        no = folder / "dead"
        no.mkdir()
        auto.prepare(no, dead, edited)
        images = [bytes.fromhex((no / (k + ".hex")).read_text().strip()[2:])
                  for k in ("creation", "runtime")]
        expect(ValueError, "rotate. Search inconclusive", cover.propose, dead, *images, edited["ast"]["contract"])
    if linked or name == "Authority":
        path = folder / (name + ".json")
        path.write_text(json.dumps(witness))
        cover.verify(raw, init, rt, data, path, None if name == "Authority" else "native")


def validate_paths(witness, data):
    for edit in ("missing", "empty", "other", "large", "string", "bool", "duplicate", "extra"):
        bad = deepcopy(witness)
        row = bad["paths"]["rotate"]
        if edit == "missing":
            del bad["paths"]["rotate"]
        elif edit == "empty":
            row.clear()
        elif edit == "other":
            row.pop()
        elif edit == "duplicate":
            row.extend(row * 20)
        elif edit == "extra":
            bad["paths"]["other"] = []
        elif edit == "string":
            row[-1][0] = "bad\nend"
        else:
            row[-1][2][0] = True if edit == "bool" else 2**256
        expect(ValueError, "", cover.checked, data, bad)


def deny_changes(raw, init, rt, data, witness):
    """Check the actual Lean predicate even for inputs the CLI filters."""
    expected, proof, _ = cover.statements(raw, init, rt, data, witness, None)
    checks = (expected + proof.removeprefix("import Expected\n").split("theorem path0")[0])
    checks += """
def rejects : Bool :=
  !trial 2 [] &&
  !trial 2 [(1,65536,[])] &&
  !trial 2 [(2,65536,[65537,1])] &&
  !trial 2 [(1,65536,[]),(2,65537,[65537,1])] &&
  !trial 2 [(1,65536,[]),(2,65536,[65537,2])] &&
  !trial 2 [(1,65536,[]),(2,65536,[65537,0])] &&
  !trial 2 [(1,65536,[]),(1,65536,[]),(2,65536,[65537,1])] &&
  !trial 2 [(1,65536,[]),(2,131072,[65537,1])] &&
  !trial 0 [(4,65536,[])] &&
  !trial 0 [(0,0,[])]
"""
    for image, body in ((b"\x00", rt), (init, rt+b"\x00")):
        checks += f"  && !IR.Auto.Reach.sample spec spec.initializer {list(image)} {list(body)} 65536 [] 0 [(0,65536,[])]\n"
    checks += "example : rejects = true := by native_decide\nend Hence.Generated\n"
    with TemporaryDirectory(dir=WORK) as tmp:
        f = Path(tmp) / "Reject.lean"
        f.write_text(checks)
        run(ROOT, "env", "lean", "--trust=0", str(f))


def main(linked):
    WORK.mkdir(exist_ok=True)
    names = ["Authority", "LoanBook", "CreditLines", "Grant", "SharedGrant", "WideBid"]
    files = [str(ROOT / f"examples/auto/{name}.hence") for name in names]
    run(ROOT, "build", cover.MODULE, "Hence.IR.Auto.Export")
    models = run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *files)
    with TemporaryDirectory(dir=WORK) as tmp:
        for name, data in zip(names, map(json.loads, models.splitlines()), strict=True):
            check(Path(tmp), name, data, linked)
    print("Checked entry paths on six contracts, missing paths and tamper controls.")


if __name__ == "__main__":
    main("--linked" in sys.argv)
