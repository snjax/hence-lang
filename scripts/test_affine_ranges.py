"""Synthesis from independent equations, divisibility guards and tight intervals."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import formula
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from test_affine import compile_ast, fail
from verify_auto import audit, obj


def reject_ambiguous():
    batches = sample("affine/Batches")
    fail(batches.replace(b"loose < size", b"loose <= size"), "no independent")
    tranches = sample("affine/Tranches")
    fail(tranches.replace(b"issued < (", b"issued <= ("), "no independent")
    sharing = sample("affine/Sharing")
    fail(sharing.replace(b"require count / 3 * 3 == count", b""), "fractional")
    for bad in [("lit", n) for n in (0, 1, -2, True, 2**256)] + [("scalar", "s")]:
        try:
            formula(("div", ("scalar", "s"), bad), {"s": 0})
        except ValueError:
            continue
        raise AssertionError("accepted unsupported layout denominator")


def scenarios(name):
    if name == "Sharing":
        method, first, second = "distribute", "accrued", "proceeds"
        accepted = [0, 3, 6, 9990]
        limit, d = 10000, 3
    elif name == "Batches":
        method, first, second = "deliver", "packed", "remaining"
        accepted = [0, 6, 1, 15, 9978]
        limit, d = 10000, 7
    else:
        method, first, second = "issue", "complete", "progress"
        accepted = [0, 10, 1, 23, 4966]
        limit, d = 5000, 11
    total = 0
    for n in [*accepted, 1, 2**256 - 1]:
        ok = n <= limit - total and (name != "Sharing" or n % d == 0)
        if ok:
            total += n
        q, r = divmod(total, d)
        if name == "Sharing":
            r = total - q
            state = dict(received=total, fee=q, net=r)
        elif name == "Batches":
            state = dict(received=total, boxes=q, loose=r)
        else:
            state = dict(issued=total, tranches=q)
        yield method, [n], "success" if ok else "revert", None, state
        yield first, [], "success", q, state
        yield second, [], "success", r, state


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
    print(name, image.slots, gas, flush=True)


def corrupt(image):
    # Keep both byte strings consistent but misprice the quotient in the getter.
    start = image.starts[1]
    index = image.runtime.index(bytes([0x60, 7]), start)
    image.runtime = image.runtime[:index + 1] + bytes([6]) + image.runtime[index + 2:]


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    reject_ambiguous()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name in ("Batches", "Sharing", "Tranches"):
            raw = sample("affine/" + name)
            parsed = parse(raw)
            pins = compile_ast(parsed, compact=False).slots
            for forced in [False, True]:
                folder = base / (name + ("Full" if forced else "Compact"))
                folder.mkdir()
                auto.prepare(folder, raw, parsed, pinned=pins if forced else None)
                image = checked_image(folder, parsed)
                assert image.slots == (pins if forced else {next(iter(pins)): 0})
                assert set(image.derived) == set(pins) - set(image.slots)
                print(folder.name, len(image.runtime), "runtime bytes", flush=True)
                if gas:
                    measure(name, raw, parsed, image, literal(folder, "creation.hex", 49152))
                if linked:
                    audit(folder, raw, parsed, create=True)
        if linked:
            raw = sample("affine/Batches")
            trial(base/"fault", "Wrong literal in runtime DIV", raw, fault=corrupt, reject=True)
            trial(base/"narrow", "Residue 6 has no representation",
                  raw.replace(b"loose < size", b"loose < 6"), reject=True)
            trial(base/"edit", "Changed divisor and output name",
                  raw.replace(b"size = 7", b"size = 13").replace(b"boxes", b"packages"))
            trial(base/"flip", "Reversed divisibility test",
                  sample("affine/Sharing").replace(b"count / 3 * 3 == count", b"count == count / 3 * 3"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="check packages and edited inputs with Lean")
    parser.add_argument("--gas", action="store_true", help="run both layouts for all inputs on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
