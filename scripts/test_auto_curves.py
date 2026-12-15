"""Synthesis and end-to-end checks for variable-divisor post-state intervals."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_affine import compile_ast, fail
from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit

CAP = 2**112 - 1
TARGET = 5_000_000_000_000


def reject_ambiguous():
    raw = sample("curves/Boundary")
    for edit in [raw.replace(b"invariant target <= x * y", b""),
                 raw.replace(b"x * y < target + x", b"x * y <= target + x"),
                 raw.replace(b"x * y < target + x", b"x * y < target + y"),
                 raw.replace(b"x * y", b"y * y")]:
        fail(edit, "no independent")
    # A stale or different right side cannot justify the divisor's identity.
    pair = sample("curves/StoredBand")
    for edit in (b"x", b"x + amount + 1"):
        fail(pair.replace(b"width = x + amount", b"width = " + edit), "no independent")
    rate = sample("curves/Rate")
    fail(rate.replace(b"rate + 1", b"rate + 2"), "no independent")


def source(name):
    if name == "Offset":
        # The divisor is now an affine expression, not just a field.
        return (sample("curves/Rate").replace(b"Rate", b"Offset")
                .replace(b"units * rate", b"rate * (units + 3)")
                .replace(b"(rate + 1) * units", b"(units + 3) * (1 + rate)")
                .replace(b"units", b"points"))
    return sample("curves/" + name)


def scenarios(name):
    if name == "TwoWay":
        x, y, k, width = 1_000_000, 5_000_000, TARGET, 1_000_000
        for side, amount in [("X", 0), ("X", 1), ("Y", 7), ("X", 99), ("Y", 0),
                             ("Y", 2**256-1), ("X", 2**256-1), ("Y", CAP // 2),
                             ("X", CAP - 1), ("X", 1), ("Y", 1)]:
            a, b = (x, y) if side == "X" else (y, x)
            ok = amount <= CAP - a
            if ok:
                k, width = x * y, a + amount
                # Equivalently subtract floor(amount*b/(a+amount)) from b.
                new = b - amount * b // width
                x, y = (width, new) if side == "X" else (new, width)
                assert k <= x * y < k + width
            state = {"x": x, "y": y, "k": k, "width": width}
            yield "sell" + side, [amount], "success" if ok else "revert", None, state
            yield "reserveX", [], "success", x, state
            yield "reserveY", [], "success", y, state
        return
    if name in ("Rate", "Offset"):
        budget, units = 0, 1
        for amount, count in [(0, 0), (5, 1), (3, 2), (9, 1), (2**256-1, 1), (0, 2**256-1),
                              (CAP - 17, 0), (1, 0), (0, CAP - 5), (0, 1)]:
            ok = budget + amount <= CAP and units + count <= CAP
            if ok:
                budget += amount
                units += count
            rate = budget // (units + (3 if name == "Offset" else 0))
            state = {"budget": budget, "points" if name == "Offset" else "units": units, "rate": rate}
            yield "add", [amount, count], "success" if ok else "revert", None, state
            yield "price", [], "success", rate, state
        return
    x, y, target = 1_000_000, 5_000_000, TARGET
    moving = name == "ProductBand"
    for amount in [0, 1, 999_999, 1, 7, 113, 2**256 - 1, CAP - 2_000_121, 1, 0]:
        before = x * y
        ok = amount <= CAP - x
        if ok:
            if moving:
                target = x * y
            x += amount
            y = -(-target // x)
        if amount == 999_999:
            # A constant lower bound can give back rounding gains.
            assert (x * y >= before) == moving
        state = {"x": x, "y": y}
        if moving:
            state["k"] = target
        yield "sell" if moving else "increase", [amount], "success" if ok else "revert", None, state
        yield "reserve", [], "success", y, state


def corrupt(image):
    # Add one to the numerator. Division now rounds *exact* prices up too.
    before = (TARGET - 1).to_bytes(6, "big")
    assert image.runtime.count(before) == 1
    image.runtime = image.runtime.replace(before, TARGET.to_bytes(6, "big"))


def main(linked, gas, history):
    WORK.mkdir(exist_ok=True)
    reject_ambiguous()
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name in ("TwoWay", "ProductBand", "Boundary", "Rate", "Offset"):
            raw = source(name)
            parsed = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, parsed)
            image = checked_image(folder, parsed)
            if name in ("Rate", "Offset"):
                # A pinned prior layout must keep its observable physical slot.
                full = compile_ast(parsed, compact=False)
                pinned = compile_ast(parsed, pinned=full.slots)
                assert pinned.slots == full.slots and not pinned.derived
                divisor = (("scalar", "units") if name == "Rate" else
                           ("add", ("scalar", "points"), ("lit", 3)))
                assert image.derived == {"rate": ("div", ("scalar", "budget"), divisor)}
                assert "rate" not in image.slots
            else:
                assert not image.derived
            init = literal(folder, "creation.hex", 49152)
            print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measure(name, raw, parsed, image, init, scenarios)
            if linked:
                audit(folder, raw, parsed, create=True)
            if history:
                from property_proof import prove
                from test_property import rejected
                if name in ("ProductBand", "TwoWay"):
                    prove(raw, b"x * y", package=folder if linked else None)
                elif name == "Boundary":
                    rejected(lambda: prove(raw, b"x * y"), "omega could not prove")
        if linked:
            # A non-exact initial band with the product written in the other
            # order still needs the floor and ceiling of the emitted DIV.
            variant = (source("Boundary").replace(b"Boundary", b"Threshold")
                       .replace(str(TARGET).encode(), str(TARGET - 1).encode())
                       .replace(b"x * y", b"y * x"))
            trial(base/"threshold", "Rounded quotient with a variable divisor", variant)
            trial(base/"fault", "Incorrect rounding in deployed bytes",
                  source("Boundary"), fault=corrupt, reject=True)
            def misdecode(image):
                image.derived["rate"] = ("div", ("scalar", "budget"), ("scalar", "budget"))
            trial(base/"wrong", "Decoder with a different divisor",
                  source("Rate"), fault=misdecode, reject=True)
            trial(base/"zero", "Allowed post-state divisor of zero",
                  source("Rate").replace(b"units += count", b"units = count"), reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="check packages and mutations with Lean")
    parser.add_argument("--gas", action="store_true", help="compare exact states and results on Anvil")
    parser.add_argument("--history", action="store_true", help="check monotonicity on the DSL or linked bytes")
    args = parser.parse_args()
    main(args.linked, args.gas, args.history)
