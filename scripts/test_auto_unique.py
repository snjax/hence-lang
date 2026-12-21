"""Two candidate post-states, including aliases and a deliberately loose invariant."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import auto
from auto_spec import model
from auto_trust import Tactics
from auto_unique import certificate
from test_property import rejected
import verify_auto as checker
from verify_auto import ROOT, WORK, run


def statement(index, raw, parsed):
    spec = parsed["ast"]["contract"]
    ctor = parsed.get("constructor")
    yield f"namespace Hence.U{index}"
    yield "open DSL"
    yield f"def source : List Nat := {list(raw)}"
    yield from model(spec, ctor)
    yield from certificate(spec, ctor, Tactics(None))
    yield f"end Hence.U{index}"


def check(folder, rows):
    blocks = ["import Hence.DSL.Property.Unique", "import Hence.DSL.Source.Factory",
              "set_option maxHeartbeats 2500000", "set_option maxRecDepth 32000",
              "set_option linter.unusedSimpArgs false"]
    for index, (file, data) in enumerate(rows):
        blocks.extend(statement(index, file.read_bytes(), data))
    source = folder / "Candidates.lean"
    source.write_text("\n".join(blocks) + "\n")
    run(ROOT, "env", "lean", "--trust=0", str(source))


def linked(folder, file, parsed):
    raw = file.read_bytes()
    checker.dependencies(*checker.SUPPORT)
    package = folder / "package"
    package.mkdir()
    auto.prepare(package, raw, parsed)
    checker.audit(package, raw, parsed, create=True)
    init, runtime, proof, _ = checker.evidence(package, raw, parsed)
    # Bypass the proof text comparison. The independently built request must
    # still require the theorem when all executable bytes remain unchanged.
    changed = proof.replace(b"theorem determined :", b"theorem dropped :")
    assert changed != proof
    rejected(lambda: checker.certify(raw, init, runtime, checker.obj(parsed["abi"]), changed),
             "uniquestate.determined")
    print("Missing state uniqueness evidence rejected at delivery")


def main(replay):
    names = ("Allocation", "Distribution", "FixedUnits", "Treasury", "Grant",
             "branches/Reservoir", "curves/StoredBand", "curves/Join", "curves/Redemption")
    files = [ROOT / "examples/auto" / (s + ".hence") for s in names]
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        # From free = 10000, allocate(0,1) now permits fees of both 0 and 1.
        loose = folder / "Loose.hence"
        loose.write_bytes(files[0].read_bytes().replace(b"fees == 10000", b"fees <= 10000"))
        files.append(loose)
        run(ROOT, "build", "Hence.DSL.Property.Unique", "Hence.DSL.Source.Factory", "Hence.IR.Auto.Export")
        parsed = run(ROOT, "env", "lean", "--run", "scripts/Auto.lean", *map(str, files))
        rows = list(zip(files, map(json.loads, parsed.splitlines()), strict=True))
        check(folder, rows[:-1])
        rejected(lambda: check(folder, rows[-1:]), "omega could not prove")
        print(f"Proved state uniqueness for {len(names)} sources and rejected the weakened sum")
        if replay:
            linked(folder, *rows[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    main(parser.parse_args().linked)
