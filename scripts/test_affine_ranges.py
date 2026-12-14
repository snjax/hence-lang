"""Synthesis from independent equations, divisibility guards and tight intervals."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from auto_ast import formula
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from test_auto_branches import ops
from test_affine import compile_ast, fail
from verify_auto import audit, obj
from backend.auto_stack import condition, remainder
from auto_proof import opcodes, starts_pair


def remainders():
    assert 6 not in opcodes(bytes.fromhex("60065f"))
    assert starts_pair(bytes.fromhex("6003810617"), 0)
    assert starts_pair(bytes.fromhex("6003811117"), 0, modulo=True)
    assert not starts_pair(bytes.fromhex("6003146003811117"), 0, modulo=True)
    x, y, d = ("arg", 0), ("arg", 1), ("lit", 257)
    rem = "mod", x, d
    for a, b in ((d, ("div", x, d)), (("div", x, d), d)):
        prod = "mul", a, b
        assert remainder(x, prod) == rem
        assert condition(("eq", x, prod)) == ("zero", rem)
        assert condition(("ne", prod, x)) == ("nonzero", rem)
    for divisor in (y, ("lit", 0), ("lit", 2**256)):
        assert remainder(x, ("mul", divisor, ("div", x, divisor))) is None
    assert remainder(x, ("mul", d, ("div", y, d))) is None
    assert remainder(x, ("mul", d, ("div", x, ("lit", 256)))) is None


def reject_ambiguous():
    batches = sample("affine/Batches")
    fail(batches.replace(b"loose < size", b"loose <= size"), "no independent")
    tranches = sample("affine/Tranches")
    fail(tranches.replace(b"issued < (", b"issued <= ("), "no independent")
    sharing = sample("affine/Sharing")
    fail(sharing.replace(b"require count / 3 * 3 == count", b""), "fractional")
    for bad in [("lit", n) for n in (0, 1, -2, True, 2**256)] + [("scalar", "missing")]:
        try:
            formula(("div", ("scalar", "s"), bad), {"s": 0})
        except ValueError:
            continue
        raise AssertionError("accepted unsupported layout denominator")


def source(name):
    if name == "Capacity":
        return (sample("affine/Batches").replace(b"Batches", b"Capacity")
                .replace(b"size + loose == received", b"size == received + loose")
                .replace(b"loose", b"spare"))
    if name == "Replace":
        return (sample("affine/Sharing").replace(b"Sharing", b"Replace")
                .replace(b"received += count", b"received = count")
                .replace(b"10000 - received", b"10000"))
    return sample("affine/" + name)


def scenarios(name):
    shares = name in ("Sharing", "Replace")
    if shares:
        method, first, second = "distribute", "accrued", "proceeds"
        accepted = [0, 3, 6, 9990]
        limit, d = 10000, 3
    elif name in ("Batches", "Capacity"):
        method, first, second = "deliver", "packed", "remaining"
        accepted = [0, 6, 1, 15, 9978]
        limit, d = 10000, 7
    else:
        method, first, second = "issue", "complete", "progress"
        accepted = [0, 10, 1, 23, 4966]
        limit, d = 5000, 11
    total = 0
    for n in [*accepted, 1, 2**256 - 1]:
        next_value = n if name == "Replace" else total + n
        ok = next_value <= limit and (not shares or n % d == 0)
        if ok:
            total = next_value
        q, r = divmod(total, d)
        if shares:
            r = total - q
            state = dict(received=total, fee=q, net=r)
        elif name == "Capacity":
            q, r = -(-total // d), -total % d
            state = dict(received=total, boxes=q, spare=r)
        elif name == "Batches":
            state = dict(received=total, boxes=q, loose=r)
        else:
            state = dict(issued=total, tranches=q)
        yield method, [n], "success" if ok else "revert", None, state
        yield first, [], "success", q, state
        yield second, [], "success", r, state


def measure(name, raw, parsed, image, init, cases=scenarios):
    import auto_tune
    import auto_workload
    tests = list(cases(name))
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
    return gas


def corrupt(image):
    # Keep both byte strings consistent but misprice the quotient in the getter.
    start = image.starts[1]
    index = image.runtime.index(bytes([0x60, 7]), start)
    image.runtime = image.runtime[:index + 1] + bytes([6]) + image.runtime[index + 2:]


def corrupt_remainder(image):
    # DIV has the same stack effect and gas as MOD, but a different value.
    mod, = [p for p, op in ops(image.runtime, 0) if op == 6]
    image.runtime = image.runtime[:mod] + bytes([4]) + image.runtime[mod+1:]


def layouts(base, name, linked, gas):
    raw = source(name)
    parsed = parse(raw)
    pins = compile_ast(parsed, compact=False).slots
    # Force physical writes in edits even when the optimizer could
    # eliminate the outputs. Check both modes on the three sources.
    edit = name in ("Capacity", "Replace")
    if edit:
        assert list(compile_ast(parsed).slots) == ["received"]
    for forced in ((True,) if edit else (False, True)):
        folder = base / (name + ("Full" if forced else "Compact"))
        folder.mkdir()
        auto.prepare(folder, raw, parsed, pinned=pins if forced else None)
        image = checked_image(folder, parsed)
        assert image.slots == (pins if forced else {next(iter(pins)): 0})
        assert set(image.derived) == set(pins) - set(image.slots)
        if not forced:
            if name in ("Batches", "Sharing", "Tranches"):
                assert sum(op == 6 for _, op in ops(image.runtime, 0)) == 1, name
            # The decoder and the surrounding getter may share a leaf.
            # Count only real opcodes, stopping at each getter's RETURN.
            for start in image.starts[1:]:
                loads = 0
                for _, op in ops(image.runtime, start):
                    if op == 0xf3:
                        break
                    loads += op == 0x54
                assert op == 0xf3 and loads == 1, (folder.name, start, loads)
        print(folder.name, len(image.runtime), "runtime bytes", flush=True)
        if gas:
            measure(name, raw, parsed, image, literal(folder, "creation.hex", 49152))
        if linked:
            audit(folder, raw, parsed, create=True)


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    remainders()
    reject_ambiguous()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name in ("Batches", "Sharing", "Tranches", "Capacity", "Replace"):
            layouts(base, name, linked, gas)
        if linked:
            raw = sample("affine/Batches")
            trial(base/"fault", "Wrong literal in runtime DIV", raw, fault=corrupt, reject=True)
            trial(base/"mod", "Substituted DIV for MOD", raw, fault=corrupt_remainder, reject=True)
            trial(base/"narrow", "Residue 6 has no representation",
                  raw.replace(b"loose < size", b"loose < 6"), reject=True)
            trial(base/"edit", "Changed divisor and output name",
                  raw.replace(b"size = 7", b"size = 13").replace(b"boxes", b"packages"))
            trial(base/"wide", "Reordered remainder with a two-byte divisor",
                  sample("affine/Tranches").replace(b"width = 11", b"width = 257")
                  .replace(b"issued - tranches * width", b"issued - width * tranches"))
            reverse = sample("affine/Sharing").replace(b"count / 3 * 3 == count", b"count == count / 3 * 3")
            trial(base/"flip", "Reversed divisibility test", reverse)
            bound = b"    require count <= 10000 - received\n"
            # Check both sides of OR. The second test must avoid SLOAD so
            # it can be evaluated even if divisibility already failed.
            first = trial(base/"first", "First modulo under OR",
                          reverse.replace(bound, b"").replace(
                              b"    received +=", b"    require count <= 9999\n" + bound + b"    received +="))
            body = list(opcodes(first.runtime, first.starts[0]))
            assert body.index(6) < body.index(0x17)
            trial(base/"nonzero", "Nonzero modulo via ISZERO", b"""contract Residue {
  state amount: Nat
  external set(x: Nat) {
    require x / 5 * 5 != x
    amount = x
  }
  external view get() = amount
}
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="check packages and edited inputs with Lean")
    parser.add_argument("--gas", action="store_true", help="run both layouts for all inputs on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
