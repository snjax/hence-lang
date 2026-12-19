"""Exercise two-residue rounding and both final ABI overflow checks.

    python3 scripts/test_auto_rounding.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, trial
from test_auto_word import MAX, measure
from verify_auto import audit
from backend.auto_word import checks, constants, quotient

WAD = 10**18
INVOICE = (ROOT / "examples/rates/Invoice.hence").read_bytes()
UNWRAPPED = INVOICE.replace(b"(wad - 1)", b"wad - 1")
NEAREST = INVOICE.replace(b"Invoice", b"Nearest").replace(b"due(", b"charge(").replace(
    b"quantity * price + (wad - 1)", b"price * quantity + 500000000000000000")


def calls(name, d, bias):
    for x in [0, 1, d//2, d-1, d, d+1, 2*d, MAX//d, MAX-1, MAX]:
        cap = min(MAX, ((MAX+1)*d-1-bias)//x) if x else MAX
        for y in dict.fromkeys([0, 1, d//2-1, d//2, d//2+1, d, cap, min(MAX, cap+1), MAX]):
            n = (x*y+bias)//d
            yield name, [x, y], n if n <= MAX else None, {}


def wrong_rounding(image):
    # PUSH1 96 → PUSH1 95. Keep all other opcodes and immediates intact.
    raw = bytes([0x60, 96])
    assert image.runtime.count(raw) == 1
    image.runtime = image.runtime.replace(raw, bytes([0x60, 95]))


def lowering():
    x, y = ("arg", 0), ("arg", 1)
    product = "mul", x, y
    for d in (2, 97, WAD, 2**128):
        for b in (0, d//2, d-1, d):
            t = "div", ("add", product, ("lit", b)), ("lit", d)
            guards = list(checks(t, []))
            assert len(guards) == (2 if b < d else 0)
            assert (quotient(t, guards) != t) == (b < d)
    partial = "sub", ("add", product, ("lit", 5)), ("lit", 6)
    assert constants(partial) == partial


def main(linked, gas):
    lowering()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for label, name, source, d, b in [("ceiling", "due", INVOICE, WAD, WAD-1),
                                          ("unwrapped", "due", UNWRAPPED, WAD, WAD-1),
                                          ("nearest", "charge", NEAREST, WAD, WAD//2)]:
            folder = base / label
            folder.mkdir()
            data = parse(source)
            auto.prepare(folder, source, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
            print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measure(source, data, image, init, calls(name, d, b))
            if linked:
                audit(folder, source, data, create=True)
        if linked:
            trial(base/"wrong", "Off by one in the quotient bias",
                  INVOICE.replace(b"10^18", b"97"), fault=wrong_rounding, reject=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative control")
    parser.add_argument("--gas", action="store_true", help="compare to unbounded arithmetic on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
