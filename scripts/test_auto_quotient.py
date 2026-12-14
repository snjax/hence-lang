"""Single-word quotients of 257-bit sums, including a simultaneous write.

    python3 scripts/test_auto_quotient.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_branches import ops
from test_auto_word import MAX, measure
from verify_auto import audit
from backend.auto_word import quotient

BLEND = b"""contract Blend {
  state held: Nat
  external pure avg(x: Nat, y: Nat) = (x + y) / 2
  external pure share(x: Nat, y: Nat) = (x + y) / 3
  external pure units(x: Nat, y: Nat) = (x + y) / 1000
  external blend(x: Nat) {
    let next = (held + x) / 2
    held = next
    return next
  }
}
"""


def scenarios():
    for name, d in [('avg', 2), ('share', 3), ('units', 1000)]:
        for x, y in [(0, 0), (MAX, 0), (1, MAX), (MAX, MAX), (MAX-1, MAX), (d-1, 1)]:
            yield name, [x, y], (x+y)//d, {'held': 0}
    held = 0
    for x in [MAX, MAX, MAX-1, 0, 1]:
        held = (held+x)//2
        yield 'blend', [x], held, {'held': held}


def wrong_carry(image):
    pos = next(p for p, op in ops(image.runtime, 0) if op == 6)
    # DIV and MOD have the same cost and arity. Change just one residue.
    image.runtime = image.runtime[:pos] + b"\x04" + image.runtime[pos+1:]


def main(linked, gas):
    x, y = ("arg", 0), ("scalar", "total")
    total = ("add", x, y)
    average = ("div", total, ("lit", 2))
    assert quotient(average, []) != average
    assert quotient(average, [("le", x, ("sub", ("lit", MAX), y))]) == average
    for d in [0, 1, 2**255+1, MAX]:
        t = ("div", total, ("lit", d))
        assert quotient(t, []) == t
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        if linked:
            trial(base / 'bad', 'Quotient instead of residue',
                  b'contract Bad { external pure avg(x: Nat, y: Nat) = (x+y)/2 }',
                  fault=wrong_carry, reject=True)
        base = base / "blend"
        base.mkdir()
        data = parse(BLEND)
        auto.prepare(base, BLEND, data)
        image = checked_image(base, data)
        init = literal(base, "creation.hex", 49152)
        print('Blend', len(init), 'creation bytes,', len(image.runtime), 'runtime bytes', flush=True)
        if gas:
            measure(BLEND, data, image, init, scenarios())
        if linked:
            audit(base, BLEND, data, create=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative control")
    parser.add_argument("--gas", action="store_true", help="run boundary calls on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
