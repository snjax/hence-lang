"""Checked full-width Nat products from scalar DSL to EVM.

    python3 scripts/test_auto_product.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_word import MAX, measure
from verify_auto import audit
from backend.auto_stack import PRODUCT

PROD = b"""contract Full {
  external pure product(x: Nat, y: Nat) = x * y
}
"""

OWNER = b"""contract Owner {
  state held: Nat
  constructor() { held = 70 }
  error Denied(Nat)
  external view quote(top: Nat) = held * top
  external set(x: Nat, fee: Nat) {
    require 0 < x else Denied(fee)
    held = x
    return held * fee
  }
}
"""

EXTRA = b"""contract Range {
  external pure total(x: Nat, y: Nat, z: Nat) = x * y + z
  external pure rate(x: Nat, y: Nat) = x * y * 7 + 9
  external pure square(x: Nat) = x * x
}
"""

TRADE = b"""contract Market {
  state recorded: Nat
  error TooLarge(Nat)
  external store(x: Nat, y: Nat) {
    require x * y <= 2^256 - 1 else TooLarge(y)
    recorded = x * y
    return x * y
  }
  external fee(x: Nat, y: Nat) {
    require x <= 2^128 - 1
    require y <= 2^128 - 1
    return x * y
  }
}
"""

EDGE = 2**128
PAIRS = [(0, MAX), (MAX, 0), (0, 0), (1, MAX), (MAX, 1), (EDGE-1, EDGE+1),
         (EDGE, EDGE), (2, MAX//2), (2, MAX//2+1), (MAX, MAX)]


def full(data):
    for x, y in PAIRS:
        yield 'product', [x, y], x*y if x*y <= MAX else None, {}


def owner(data):
    denied, = data['errorTags']
    yield 'quote', [0], 0, {'held': 70}
    yield 'quote', [MAX], None, {'held': 70}
    # Earlier typed failure wins over an unrepresentable result.
    yield 'set', [0, MAX], f'0x{denied:08x}{MAX:064x}', {'held': 70}
    yield 'set', [1, MAX], None, {'held': 70}
    # The result uses the original held, even when the slot is changed.
    yield 'set', [3, 2], 140, {'held': 3}
    yield 'set', [MAX, MAX//3], MAX, {'held': MAX}
    yield 'quote', [0], 0, {'held': MAX}


def extra(data):
    for x, y, z in [(MAX, 0, MAX), (MAX//2, 2, 1), (MAX//2, 2, 2), (2, MAX, 0)]:
        n = x*y + z
        yield 'total', [x, y, z], n if n <= MAX else None, {}
    for x, y in [(MAX, 0), ((MAX-9)//7, 1), ((MAX-9)//7+1, 1), (EDGE, EDGE)]:
        n = x*y*7 + 9
        yield 'rate', [x, y], n if n <= MAX else None, {}
    for x in [0, EDGE-1, EDGE, MAX]:
        yield 'square', [x], x*x if x*x <= MAX else None, {}


def market(data):
    large, = data['errorTags']
    held = 0
    for x, y in PAIRS:
        out = x*y if x*y <= MAX else f'0x{large:08x}{y:064x}'
        if isinstance(out, int):
            held = out
        yield 'store', [x, y], out, {'recorded': held}
    for x, y in [(EDGE-1, EDGE-1), (EDGE, 0), (0, EDGE)]:
        yield 'fee', [x, y], x*y if max(x, y) < EDGE else None, {'recorded': held}


def wrong_operand(image):
    # Test x*x for overflow but return x*y. Keep the entire guard intact.
    code = bytearray(image.runtime)
    pc = code.index(PRODUCT)
    assert code[pc-1] == 0x82
    code[pc-1] = 0x80
    image.runtime = bytes(code)


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        if linked:
            trial(base / 'bad', 'Product guarded by a square', PROD, fault=wrong_operand, reject=True)
        for name, raw, calls in [('Full', PROD, full), ('Owner', OWNER, owner),
                                 ('Extra', EXTRA, extra), ('Market', TRADE, market)]:
            data = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
            if name == 'Market':
                # Only the store needs a product guard. fee is statically bounded.
                assert image.runtime.count(PRODUCT) == 1
            print(name, len(init), 'creation bytes,', len(image.runtime), 'runtime bytes', flush=True)
            if gas:
                measure(raw, data, image, init, calls(data))
            if linked:
                audit(folder, raw, data, create=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative control")
    parser.add_argument("--gas", action="store_true", help="run boundary calls on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
