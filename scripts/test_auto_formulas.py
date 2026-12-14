"""Check that source-level arithmetic definitions lower to ordinary certified scalar code."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit, evidence, obj, run


def inline_pair(source):
    raw = source[:source.index(b"  formula product")] + source[source.index(b"  constructor"):]
    raw = raw.replace(b"product()", b"x * y")
    for left, right in (("x", "y"), ("y", "x")):
        raw = raw.replace(f"quote({left}, {right}, amount)".encode(),
                          f"amount * net * {right} / ({left} * 1000 + amount * net)".encode())
    return raw


def scenarios(name):
    # method, arguments, status, optional Nat return value and full stored state
    if name == "Pair":
        x, y = 1_000_000, 5_000_000
        out = (997 * 8000 * y) // (1000 * x + 997 * 8000)
        yield "previewX", [8000], "success", out, dict(x=x, y=y)
        x, y = x + 8000, y - out
        yield "sellX", [8000], "success", out, dict(x=x, y=y)
        back = (997 * out * x) // (1000 * y + 997 * out)
        x, y = x - back, y + out
        yield "sellY", [out], "success", back, dict(x=x, y=y)
        assert back < 8000 and x * y >= 5_000_000_000_000
        yield "sellX", [0], "success", 0, dict(x=x, y=y)
        yield "sellX", [2**112], "revert", None, dict(x=x, y=y)
    else:
        yield "book", [300], "success", None, dict(available=800, taken=1200)
        yield "book", [400], "success", None, dict(available=800, taken=1200)
        yield "book", [2**256 - 1], "success", None, dict(available=800, taken=1200)
        yield "cancel", [301], "revert", None, dict(available=800, taken=1200)
        yield "remaining", [], "success", 800, dict(available=800, taken=1200)
        yield "cancel", [300], "success", None, dict(available=2000, taken=0)


def measure(name, raw, parsed, image, init):
    import auto_tune
    import auto_workload
    tests = list(scenarios(name))
    calls = [dict(name=f"m{i}", method=m, args=a) for i, (m, a, *_) in enumerate(tests)]
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(obj(dict(version=1, calls=calls)), parsed, users, raw)
        observed, gas = auto_tune.measure(rpc, users, profile, init, image)
    for i, (_, _, status, result, fields) in enumerate(tests):
        trace = observed["calls"][f"m{i}"]
        assert trace["result"] == status and not trace["logs"]
        assert trace["output"] == ("0x" if result is None else f"0x{result:064x}")
        assert trace["state"]["fields"] == {k: fields[k] for k in image.slots}
    print(name, gas, flush=True)


def main(linked, gas, history=False):
    WORK.mkdir(exist_ok=True)
    run(ROOT, "build", "FormalEVM.DSL.Source.Factory", "FormalEVM.DSL.Service.Source",
        "FormalEVM.DSL.Bounded.Source")
    for suite in ("SourceFormula", "SourceExtensions"):
        print(run(ROOT, "env", "lean", "--run", f"tests/{suite}.lean").strip(), flush=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name in ("Seats", "Pair"):
            folder = base / name
            folder.mkdir()
            raw = sample("formulas/" + name)
            parsed = parse(raw)
            auto.prepare(folder, raw, parsed)
            image = checked_image(folder, parsed)
            assert len(image.entries) == 3 and len(image.slots) + len(image.derived) == 2
            print(name, len(image.runtime), "runtime bytes", flush=True)
            if name == "Pair":
                inline = inline_pair(raw)
                assert parse(inline) == parsed
                plain = base / "inline"
                plain.mkdir()
                auto.prepare(plain, inline, parsed)
                for item in ("abi.json", "plan.json", "runtime.hex", "creation.hex"):
                    assert (plain / item).read_bytes() == (folder / item).read_bytes()
                try:
                    evidence(folder, inline, parsed, create=True)
                except ValueError as e:
                    assert str(e) == "source mismatch"
                else:
                    raise AssertionError("accepted different source with identical AST and bytecode")
            if gas:
                measure(name, raw, parsed, image, literal(folder, "creation.hex", 49152))
            if linked or (history and name == "Pair"):
                audit(folder, raw, parsed, create=True)
            if history and name == "Pair":
                from property_proof import prove
                prove(raw, b"product()", package=folder)
            if linked:
                if name == "Seats":
                    changed = trial(base / "group", "Changed formula in both branches",
                                    raw.replace(b"groups * 4", b"groups * 7"))
                else:
                    changed = trial(base / "edit", "Changed fee for all three calls",
                                    raw.replace(b"997", b"995"))
                    trial(base / "bad", "Invalid price violates product floor",
                          raw.replace(b"997", b"1001"), reject=True)
                assert changed.runtime != image.runtime


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay packages and edited formulas in Lean")
    parser.add_argument("--gas", action="store_true", help="check stateful calls on a local Anvil")
    parser.add_argument("--history", action="store_true", help="prove product monotonicity on all finite runs")
    opts = parser.parse_args()
    main(opts.linked, opts.gas, opts.history)
