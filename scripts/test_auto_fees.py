"""Scaled post-state intervals, fee changes and history on deployed bytes."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from property_proof import prove
from test_affine import fail
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_curves import CAP, source
from test_property import rejected
from verify_auto import evidence
from backend.auto_affine import expression


def sharing():
    # Match subexpressions by their coefficients, independently of order.
    d = expression({("i",): 7, ("j",): 11}, {})
    top = {("k",): 3, ("j",): 11, ("i",): 7, (): -1}
    k = ("mul", ("scalar", "k"), ("lit", 3))
    assert expression(top, {}, d) == ("sub", ("add", k, d), ("lit", 1))
    for bad in ({("k",): 3, ("i",): 7}, {**top, ("i",): 6}, {**top, ("j",): -11}):
        assert expression(bad, {}, d) == expression(bad, {})


def scenarios(fee, scale):
    x, y = 1_000_000, 5_000_000
    for side, amount in [("X", 0), ("X", 1), ("Y", 7), ("X", 1_000_000), ("Y", 1_000_000),
                         ("Y", 0), ("Y", 2**256 - 1), ("X", 2**256 - 1),
                         ("Y", CAP // 2), ("X", CAP - 1), ("X", 1), ("Y", 1)]:
        a, b = (x, y) if side == "X" else (y, x)
        ok = amount <= CAP - a
        if ok:
            # Independent quote by rounding the payout down. The DSL rounds
            # the reserve up and must not round the fee itself to whole units.
            net = amount * (scale - fee)
            width = scale * a + net
            new = b - net * b // width
            before = x * y
            x, y = (a + amount, new) if side == "X" else (new, a + amount)
            remainder = width * new - scale * before
            assert 0 <= remainder < width
            assert scale * (x * y - before) == fee * amount * new + remainder
        state = {"x": x, "y": y}
        yield "sell" + side, [amount], "success" if ok else "revert", None, state
        yield "reserveX", [], "success", x, state
        yield "reserveY", [], "success", y, state


def controls(base, raw):
    # Paying for more input than actually deposited decreases x*y even
    # though the rounded quotient still satisfies the local interval.
    overpay = raw.replace(b"scale - fee", b"scale + fee")
    a, b = 1_000_000, 5_000_000
    assert 2 * a * (b - 1003 * b // 2003) < a * b
    rejected(lambda: prove(overpay, b"x * y"), "omega could not prove")
    # A different, valid fee preserves the same history property. Its
    # runtime and constructor must nevertheless fail the original contract.
    edited = raw.replace(b"fee = 3", b"fee = 5")
    data = parse(edited)
    folder = base / "other"
    folder.mkdir()
    auto.prepare(folder, edited, data)
    other = checked_image(folder, data)

    def wrong(image):
        assert image.starts == other.starts and image.runtime != other.runtime
        image.runtime = other.runtime

    trial(base / "wrong", "Runtime of another fee", raw, fault=wrong, reject=True)


def growth(raw):
    # State the fee term on the opposite side of the inequality. This
    # requires exposing gross - width = fee * amount across captures.
    return (raw.replace(b"    a += amount", b"    let gross = (a + amount) * scale\n    a += amount")
            .replace(b"k <= width * b && width * b < k + width",
                     b"k + fee * amount * b <= gross * b && gross * b < k + fee * amount * b + width"))


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    sharing()
    raw = source("FeeBand")
    rejected(lambda: parse(raw.replace(b"fee = 3", b"fee = 1001")), "invalid dsl")
    expanded = growth(raw)
    fail(expanded.replace(b"(a + amount) * scale", b"(a + amount + 1) * scale"), "no independent")
    fail(expanded.replace(b"amount * net", b"amount * scale"), "no independent")
    edited = (raw.replace(b"scale = 1000", b"scale = 10000").replace(b"fee = 3", b"fee = 25")
              .replace(b"a * scale + amount * net", b"net * amount + scale * a"))
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        if linked:
            controls(base, raw)
        for name, text, fee, scale in [("TwoWay", source("TwoWay"), 0, 1),
                                       ("FeeBand", raw, 3, 1000), ("Growth", expanded, 3, 1000),
                                       ("Edited", edited, 25, 10000)]:
            data = parse(text)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, text, data)
            image = checked_image(folder, data)
            assert set(image.slots) == {"x", "y"} and not image.derived
            init = literal(folder, "creation.hex", 49152)
            if name == "Growth":
                assert text != raw and init == literal(base / "FeeBand", "creation.hex", 49152)
            print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measure(name, text, data, image, init, lambda _: scenarios(fee, scale))
            if linked:
                # One replay proves both the concrete deployment and the
                # history. The temporary package never leaves this process.
                _, _, _, manifest = evidence(folder, text, data, create=True)
                (folder / "manifest.json").write_bytes(manifest)
                prove(text, b"x * y", package=folder)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay bytecode and history proofs and controls")
    parser.add_argument("--gas", action="store_true", help="run identical Anvil workloads")
    args = parser.parse_args()
    main(args.linked, args.gas)
