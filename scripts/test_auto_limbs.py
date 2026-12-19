"""Both factors span uint256, even when their product exceeds one word.

    python3 scripts/test_auto_limbs.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, trial
from test_auto_quotient import wrong_carry
from test_auto_word import MAX, measure
from verify_auto import audit
from backend.auto_word import checks, quotient

WAD = (ROOT / "examples/rates/Wide.hence").read_bytes()
Q128 = WAD.replace(b"wad", b"scale").replace(b"10^18", b"2^128")
DYNAMIC = (ROOT / "examples/rates/Price.hence").read_bytes()
ONE = WAD.replace(b"10^18", b"1")
TWO = WAD.replace(b"10^18", b"2")
BOOK = b"""contract Basket {
  state stock: Nat
  error Denied(Nat)
  external exchange(x: Nat, k: Nat) {
    require x != 17 else Denied(k)
    let next = k * x / 97
    stock = next
    return next
  }
}
"""


def pairs(d):
    # Probe both quotient thresholds. At x=d+1 and y=MAX the leading
    # product equals MAX, but adding floor(y/d) must cause a revert.
    for x in [0, 1, d-1, d, d+1, 2*d, MAX//d, MAX-1, MAX]:
        cap = min(MAX, ((MAX+1)*d-1)//x) if x else MAX
        for y in dict.fromkeys([0, 1, d, cap, min(MAX, cap+1), MAX]):
            yield x, y


def calls(d, data):
    stock = 0
    if d is None:
        tag, = data["errorTags"]
        for scale in (0, 1, 2, 10**18, 2**128, 2**128+1, MAX):
            if 0 < scale <= 2**128:
                args = [(0, MAX), (MAX, 0), (MAX, 1), (MAX, scale), (scale+1, MAX),
                        (scale, MAX), (2*scale, MAX), (MAX, MAX), (scale-1, scale+1)]
            else:
                args = [(0, 0), (MAX, 0), (MAX, MAX)]
            for x, k in args:
                out = None
                if scale > 2**128:
                    out = f"0x{tag:08x}{scale:064x}"
                elif scale and (n := x*k//scale) <= MAX:
                    out = n
                yield 'quote', [x, k, scale], out, {}
        return
    if not data["errorTags"]:
        for x, y in pairs(d):
            n = x*y//d
            yield 'value', [x, y], n if n <= MAX else None, {}
        return
    denied, = data["errorTags"]
    for k, x in [*pairs(d), (MAX, 17), (MAX, d), (MAX, d+1), (2*d, MAX)]:
        n = x*k//d
        if x == 17:
            out = f"0x{denied:08x}{k:064x}"
        elif n <= MAX:
            stock = out = n
        else:
            out = None
        yield 'exchange', [x, k], out, {'stock': stock}


def lowering():
    x, y = ("arg", 0), ("arg", 1)
    for d in (2, 97, 10**18, 2**128):
        t = "div", ("mul", x, y), ("lit", d)
        guards = list(checks(t, []))
        assert len(guards) == 2
        assert quotient(t, guards) != t
        assert quotient(t, guards[:1]) == quotient(t, guards[1:]) == t
    divisor = ("arg", 2)
    dynamic = "div", ("mul", x, y), divisor
    assert not list(checks(dynamic, []))
    assert not list(checks(dynamic, [("le", divisor, ("lit", 2**128+1))]))
    assert len(list(checks(dynamic, [("le", divisor, ("lit", 2**128))]))) == 2
    for d in (0, 1, 2**128+1, MAX):
        t = "div", ("mul", x, y), ("lit", d)
        assert not list(checks(t, []))


def main(linked, gas):
    lowering()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for label, raw, d in [('Price', DYNAMIC, None), ('Unit', ONE, 1),
                              ('WAD', WAD, 10**18), ('Q128', Q128, 2**128),
                              ('Basket', BOOK, 97), ('Two', TWO, 2)]:
            folder = base / label
            folder.mkdir()
            data = parse(raw)
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
            print(label, len(init), 'creation bytes,', len(image.runtime), 'runtime bytes', flush=True)
            if gas:
                measure(raw, data, image, init, calls(d, data))
            if linked:
                audit(folder, raw, data, create=True)
        if linked:
            trial(base / 'bad', 'Carry calculated from a quotient', WAD,
                  fault=wrong_carry, reject=True, reason="counterexample")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative control")
    parser.add_argument("--gas", action="store_true", help="run boundary calls on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
