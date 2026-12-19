"""Full-width rates including rounding and ABI overflow.

    python3 scripts/test_auto_muldiv.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import ROOT, WORK, auto, checked_image, literal, parse, trial
from test_auto_quotient import wrong_carry
from test_auto_word import MAX, measure
from verify_auto import audit
from backend.auto import lower_tests
from backend.auto_word import checks, quotient
from scripts.auto_ast import Notice

PRORATA = (ROOT / "examples/ProRata.hence").read_bytes()
RATES = (ROOT / "examples/rates/Rates.hence").read_bytes()
FRACTION = (ROOT / "examples/rates/Fraction.hence").read_bytes()
POLICY = (ROOT / "examples/rates/Policy.hence").read_bytes()
GUARDED = (ROOT / "examples/rates/Guarded.hence").read_bytes()
WEIGHTS = (ROOT / "examples/rates/Weights.hence").read_bytes()
BATCH = b"""contract Batch {
  state gross: Nat
  error Denied(Nat)
  external book(x: Nat) {
    require 0 < x else Denied(gross)
    let next = x * 997 / 1000
    gross = next
    return next
  }
  external view net() = (gross * 13 + 96) / 97
}
"""

WAD = b"""contract Wad {
  external pure net(x: Nat) = x * 997012345678901234 / 1000000000000000000
}
"""


def prorata(data):
    for x, y in [(0, 0), (MAX//997, MAX), (MAX//997+1, MAX), (MAX, 0), (MAX, MAX)]:
        yield 'net', [x, y], x*997//1000 + y//1000, {}


def rates(data):
    cap = ((MAX+1)*1000 - 1)//1001
    for name, k, b in [('floor', 997, 0), ('ceil', 997, 999), ('gross', 1001, 0)]:
        for x in [0, 1, 999, 1000, 1001, MAX//k, MAX//k+1, cap, cap+1, MAX]:
            n = (x*k+b)//1000
            yield name, [x], n if n <= MAX else None, {}


def guarded(data):
    tag, = data["errorTags"]
    for x in [0, 1, 1000, MAX//997+1, MAX]:
        price = x*997//1000
        failure = f'0x{tag:08x}{price:064x}'
        for limit in [0, price, price+1]:
            yield 'settle', [x, limit], price if price >= limit else failure, {}


def weights(data):
    for method, weight in [('share', 3), ('rebate', 4)]:
        for x in [0, 1000, MAX//997+1, MAX]:
            net = x*997//1000
            # Inputs on either side of the precise output threshold.
            cap = min(MAX, ((MAX-net+1)*1000-1)//weight)
            for y in [0, 1000, cap, min(MAX, cap+1), MAX]:
                out = net + y*weight//1000
                yield method, [x, y], out if out <= MAX else None, {}


def batch(data):
    denied, = data["errorTags"]
    old = 0
    for x in [1, 1000, MAX, 0, MAX//997+1]:
        if x:
            old = x*997//1000
            result = old
        else:
            result = f'0x{denied:08x}{old:064x}'
        yield 'book', [x], result, {'gross': old}
        yield 'net', [], (old*13+96)//97, {'gross': old}


def wad(data):
    k = 997012345678901234
    for x in [0, 1, 10**18-1, 10**18, MAX//k, MAX//k+1, MAX-1, MAX]:
        yield 'net', [x], x*k//10**18, {}


def policy(data):
    denied, = data["errorTags"]
    old = 0
    for k in [0, 1, 9970, 10001, 9999, 10000, MAX]:
        result = f'0x{denied:08x}{k:064x}'
        if k <= 10000:
            old = result = k
        yield 'set', [k], result, {'rate': old}
        for x in [0, 1, 10000, MAX-1, MAX]:
            n = (x*old+9999)//10000
            yield 'net', [x], x*old//10000, {'rate': old}
            yield 'ceil', [x], n, {'rate': old}
            yield 'quote', [x, k], n if k <= 10000 else result, {'rate': old}


def fraction(data):
    large, invalid = data["errorTags"]
    bound = 1 << 128
    for x in [0, 1, bound-1, MAX-1, MAX]:
        for k, d in [(0, 0), (1, 0), (0, 1), (1, 1), (7, 13), (997, 1000),
                     (bound-1, bound), (bound, bound), (bound, bound-1),
                     (bound, bound+1), (MAX, bound+1), (MAX, MAX)]:
            out = None
            if k > d:
                out = f"0x{invalid:08x}{k:064x}{d:064x}"
            elif d > bound:
                out = f"0x{large:08x}{d:064x}"
            elif d:
                out = x*k//d
            yield 'proRata', [x, k, d], out, {}
            yield 'share', [k, d, x], out if isinstance(out, int) else None, {}


def decisions():
    x, d = ("arg", 0), ("lit", 1000)
    ratio = ("div", ("mul", x, ("lit", 997)), d)
    assert quotient(ratio, []) != ratio
    pro_rata = ("add", ratio, ("div", ("arg", 1), d))
    assert quotient(pro_rata, []) != pro_rata
    assert not list(checks(pro_rata, []))
    assert not list(checks(ratio, []))
    assert quotient(ratio, [("le", x, ("lit", MAX//997))]) == ratio
    # Multiplying even the residue would overflow. Keep this candidate
    # outside the split rule and leave verification to the normal path.
    unsafe = ("div", ("mul", x, ("lit", MAX)), d)
    assert quotient(unsafe, []) == unsafe
    k = ("arg", 1)
    variable = ("div", ("mul", x, k), d)
    assert quotient(variable, []) == variable
    assert quotient(variable, [("le", k, d)]) != variable
    # Keep the failed check's operands and payload independent of its
    # own success. A later guard can use the bound it established.
    bound, limit = ("le", k, d), ("le", variable, x)
    why = Notice("Rate", ("uint",), (variable,))
    split = quotient(variable, [bound])
    lowered, tail = lower_tests({bound: why, limit: why}, [], ())
    price = ("le", split, x)
    assert list(lowered) == [bound, price] and not tail
    assert lowered[bound] == why and lowered[price].args == (split,)
    # Two syntactically distinct tests can normalize to the same key.
    # Never overwrite the first error or merge pre/post static gates.
    explicit = {limit: why, price: None}
    assert lower_tests(explicit, [], (bound,)) == (explicit, [])
    assert lower_tests({limit: why}, [price], (bound,)) == ({limit: why}, [price])
    total = ("arg", 2)
    dynamic = ("div", ("mul", x, k), total)
    known = ("le", k, total)
    cap = ("le", total, ("lit", 2**128))
    assert quotient(dynamic, [known, cap]) != dynamic
    assert quotient(dynamic, [known]) == dynamic
    assert quotient(dynamic, [cap]) == dynamic
    assert quotient(dynamic, [known, ("le", total, ("lit", 2**128+1))]) == dynamic
    large = ("div", ("mul", x, ("lit", 1001)), d)
    cap = ((MAX+1)*1000-1)//1001
    assert list(checks(large, [])) == [("le", x, ("lit", cap))]
    assert not list(checks(large, [("le", x, ("lit", cap))]))


def main(linked, gas):
    decisions()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        if linked:
            trial(base / 'bad', 'Fee with quotient replacing remainder',
                  b'contract Bad { external pure net(x: Nat) = x * 997 / 1000 }',
                  fault=wrong_carry, reject=True, reason="counterexample")
            # Change the rate and use that same quote for two more effects.
            booking = (GUARDED.replace(b'997', b'975')
                       .replace(b'contract Guarded {',
                                b'contract Booking {\n  state paid: Nat\n  event Quoted(indexed address, Nat)')
                       .replace(b'return price',
                                b'paid = price\n    emit Quoted(msg.sender, price)\n    return price'))
            trial(base / 'booking', 'Price to storage and event', booking)
        for name, raw, calls in [('Rates', RATES, rates), ('Batch', BATCH, batch),
                                 ('Wad', WAD, wad), ('Policy', POLICY, policy),
                                 ('Fraction', FRACTION, fraction), ('ProRata', PRORATA, prorata),
                                 ('Guarded', GUARDED, guarded), ('Weights', WEIGHTS, weights)]:
            data = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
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
