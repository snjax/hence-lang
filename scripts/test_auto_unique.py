"""Two candidate post-states, including aliases and a deliberately loose invariant."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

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


def delivery_profiles():
    # Inspect each request independently of the producer. The constructor and
    # the runtime must share one deployment witness, also for metered images.
    method = {"name": "f", "type": "function"}
    for profile, count, pred, rule in (
        ("Deploy", 0, "Plain d", "plain"),
        ("Parameter", 1, "Factory d entry", "single"),
        ("Batch", 2, "Factory d entry", "batch"),
    ):
        abi = [method]
        if count:
            abi.append({"type": "constructor", "inputs": [{}] * count})
        for priced in (False, True):
            options = dict(fees=[2000], creation_limit=90000) if priced else {}
            with patch.object(checker.auto_trust, "check") as gate, patch.object(checker, "dependencies") as deps:
                checker.certify(b"", b"\x01", b"\x02", checker.obj(abi), b"import Hence.IR.Auto.Deploy\n",
                                batch=count == 2, **options)
            gate.assert_called_once()
            deps.assert_called_once()
            targets = set(deps.call_args.args)
            assert {n for n in targets if ".Lifecycle." in n} == {"Hence.IR.Auto.Lifecycle." + profile}
            assert ("Hence.IR.Auto.Fulfillment" in targets) == priced
            expected, binding = gate.call_args.args[2:4]
            assert gate.call_args.kwargs["inventory"] == "auto-" + profile + ("-gas" if priced else "")
            assert f"import Hence.IR.Auto.Lifecycle.{profile}\n" in expected
            assert f"IR.Auto.Lifecycle.{pred} l [1] code ∧" in expected
            assert f"IR.Auto.Lifecycle.{rule} Generated.verified" in binding
            assert ("IR.Auto.Fulfilled d l j f o" in expected) == priced
            assert ("IR.Auto.fulfill Generated.UniqueState.determined" in binding) == priced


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
    replay = checker.auto_trust.check

    def weaken(package, folder, expected, binding, *args, **kwargs):
        rule = "IR.Auto.Lifecycle.plain Generated.verified Generated.storageMap Generated.transparent"
        assert binding.count(rule) == 1
        return replay(package, folder, expected, binding.replace(rule, "Generated.storageMap"),
                      *args, **kwargs)

    with patch.object(checker.auto_trust, "check", weaken):
        rejected(lambda: checker.certify(raw, init, runtime, checker.obj(parsed["abi"]), proof),
                 "ir.auto.lifecycle.plain")
    print("Storage layout alone cannot discharge the creation and history obligation")


def main(replay):
    names = ("Allocation", "Distribution", "FixedUnits", "Treasury", "Grant",
             "branches/Reservoir", "curves/StoredBand", "curves/Join", "curves/Redemption")
    files = [ROOT / "examples/auto" / (s + ".hence") for s in names]
    WORK.mkdir(exist_ok=True)
    delivery_profiles()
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
