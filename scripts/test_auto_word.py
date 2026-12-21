"""ABI range checks for scalar Nat results.

    python3 scripts/test_auto_word.py --linked --gas
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_tune
import auto_workload
from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_branches import ops
from verify_auto import audit, obj
from backend.auto_word import MAX, checks, scaled_debit

WIDE = b"""contract Word {
  external pure shift(x: Nat) = x + 17
  external pure offset(x: Nat) = 9 + x
  external pure scaled(x: Nat) = x * 3
  external pure double(x: Nat) = 2 * x
  external pure tri(x: Nat, y: Nat, z: Nat) = x + y + z
  external pure rate(x: Nat) = (x + 2) * 5 + 11
}
"""

STATE = b"""contract Owner {
  state held: Nat
  constructor() { held = 70 }
  error Denied(Nat)
  external view quote(top: Nat) = held + top
  external set(x: Nat, fee: Nat) {
    require 0 < x else Denied(fee)
    held = x
    return held + fee
  }
}
"""

SAFE = b"""contract Safe {
  state held: Nat
  invariant held <= 10000
  external view quote() = held + 17
  external limited(x: Nat, y: Nat) {
    require x <= 1000
    require y <= 2000
    return x + y
  }
  external capped(x: Nat) {
    require x <= 2^256 - 1 - held
    return held + x
  }
}
"""


def pure():
    for name, scale, bias in [('shift', 1, 17), ('offset', 1, 9), ('scaled', 3, 0),
                              ('double', 2, 0), ('rate', 5, 21)]:
        cap = (MAX - bias) // scale
        for x in [0, cap, cap + 1]:
            yield name, [x], x * scale + bias if x <= cap else None, {}
    for args in [[MAX - 12, 5, 7], [MAX, 1, 0], [1, 0, MAX], [MAX, MAX, MAX]]:
        yield 'tri', args, sum(args) if sum(args) <= MAX else None, {}


def state(data):
    denied, = data['errorTags']
    yield 'quote', [MAX - 70], MAX, {'held': 70}
    yield 'quote', [MAX - 69], None, {'held': 70}
    # Typed denial takes priority even if the result would overflow.
    yield 'set', [0, MAX], f'0x{denied:08x}{MAX:064x}', {'held': 70}
    yield 'set', [5, MAX], None, {'held': 70}
    # Returns use the entry state even when the same slot is written.
    yield 'set', [5, MAX - 70], MAX, {'held': 5}
    yield 'set', [MAX, 0], 5, {'held': MAX}
    yield 'quote', [1], None, {'held': MAX}


def safe():
    yield 'quote', [], 17, {'held': 0}
    yield 'limited', [1000, 2000], 3000, {'held': 0}
    yield 'limited', [2000, 1000], None, {'held': 0}
    yield 'capped', [MAX], MAX, {'held': 0}


def measure(raw, data, image, init, scenarios):
    scenarios = list(scenarios)
    calls = [dict(name=f"c{i}", method=m, args=args)
             for i, (m, args, _, _) in enumerate(scenarios)]
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(obj(dict(version=1, calls=calls)), data, users, raw)
        observed, gas = auto_tune.measure(rpc, users, profile, init, image)
    for i, (name, args, out, fields) in enumerate(scenarios):
        step = observed["calls"][f"c{i}"]
        ok = isinstance(out, int)
        assert step["result"] == ("success" if ok else "revert"), (name, args, step)
        assert step["output"] == (f"0x{out:064x}" if ok else out or "0x"), (name, args, step)
        assert step["state"]["fields"] == fields
        assert step["logs"] == []
    print(gas, flush=True)


def wrong_limit(image):
    # Accept one more input for x * 3. Leave ABI and constructor intact.
    pc, = [p for p, op in ops(image.runtime, image.starts[0]) if op == 0x7f]
    code = bytearray(image.runtime)
    assert int.from_bytes(code[pc+1:pc+33], 'big') == MAX // 3
    code[pc + 32] += 1
    image.runtime = bytes(code)


def bypass_static(image):
    # Return REVERT instead of a static exception on overflow after a write.
    instructions = iter(ops(image.runtime, image.starts[1]))
    next(p for p, op in instructions if op == 0x19)
    pc = next(p for p, op in instructions if op == 0x57)
    code = bytearray(image.runtime)
    assert code[pc - 2] == 0x60 and code[pc - 1] != image.reject
    code[pc - 1] = image.reject
    image.runtime = bytes(code)


FLAT = b"""contract Flat {
  external pure keep(x: Nat) = (0 + x * 1) - 0
  external pure swap(x: Nat) = 1 * (x / 1 + 0)
  external pure drop(x: Nat) = (x + 2) * 0
  external pure blank(x: Nat) = 0 * x
}
"""

BOX = b"""contract Box {
  state held: uint256
  constructor() { held = 12 }
  external set(x: Nat) { held = ((1 * x + 0) - 0) / 1 return 0 * held }
  external view peek() = held * 1 - 0
}
"""

EDGES = b"""contract Edges {
  external pure ratio(x: Nat, d: Nat) = 0 * (x / d)
  external pure gap(x: Nat, y: Nat) = (x - y) * 0
  external pure total(x: Nat) = ((x + 6) - 5) * 1
}
"""


def swap_gap(image):
    # Invert only the remaining subtraction guard. Keep the result at zero.
    code = bytearray(image.runtime)
    pc, = [p for p, op in ops(code, image.starts[1]) if op == 0x10]
    code[pc] = 0x11
    image.runtime = bytes(code)


def identities(base, linked, gas):
    def assemble(name, raw):
        data = parse(raw)
        folder = base / name
        folder.mkdir()
        auto.prepare(folder, raw, data)
        return data, folder, checked_image(folder, data), literal(folder, "creation.hex", 49152)

    # MAX + 2 is a valid intermediate Nat. The final value MAX + 1 must fail.
    for name, raw, direct, scenarios in [
        ("Flat", FLAT, FLAT.replace(b"(0 + x * 1) - 0", b"x").replace(b"1 * (x / 1 + 0)", b"x")
                           .replace(b"(x + 2) * 0", b"0").replace(b"0 * x", b"0"),
         [("keep", [17], 17, {}), ("swap", [MAX], MAX, {}),
          ("drop", [MAX], 0, {}), ("blank", [23], 0, {})]),
        ("Box", BOX, BOX.replace(b"((1 * x + 0) - 0) / 1", b"x").replace(b"0 * held", b"0")
                        .replace(b"held * 1 - 0", b"held"),
         [("set", [14], 0, {"held": 14}), ("peek", [], 14, {"held": 14})]),
        ("Edges", EDGES, EDGES.replace(b" = 0 * (x / d)", b" { require 0 < d return 0 }")
                              .replace(b" = (x - y) * 0", b" { require y <= x return 0 }")
                              .replace(b"((x + 6) - 5) * 1", b"x + 1"),
         [("ratio", [MAX, 2], 0, {}), ("ratio", [MAX, 0], None, {}),
          ("gap", [0, 1], None, {}), ("gap", [MAX, 2], 0, {}),
          ("total", [MAX], None, {}), ("total", [MAX-1], MAX, {})]),
    ]:
        data, folder, image, init = assemble(name, raw)
        _, _, ref, deployment = assemble(name + "Direct", direct)
        assert (init, image.runtime) == (deployment, ref.runtime)
        print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
        if gas:
            measure(raw, data, image, init, scenarios)
        if linked:
            audit(folder, raw, data, create=True)
    if linked:
        trial(base / "gap", "Swapped subtraction guard", EDGES, fault=swap_gap, reject=True)


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    x, y = ('arg', 0), ('arg', 1)
    total = ('add', x, y)
    # An intermediate result may legitimately exceed the ABI word width.
    for op in ['sub', 'div']:
        assert not list(checks((op, total, ('lit', 2)), []))
    assert not list(checks(total, [('le', x, ('sub', ('lit', MAX), y))]))
    assert not list(checks(total, [('le', ('add', y, x), ('scalar', 'cap'))]))
    assert not list(checks(total, [('le', x, ('sub', ('lit', MAX + 1), ('lit', 2))),
                                   ('lt', y, ('lit', 2))]))
    rate = ('add', ('mul', ('add', x, ('lit', 2)), ('lit', 5)), ('lit', 11))
    assert list(checks(rate, [])) == [('le', x, ('lit', (MAX - 21) // 5))]
    # Direct multiplication is still cheaper after a proven operand bound.
    for k in (2, 7, MAX):
        factor = ('lit', k)
        for debit in (('mul', x, factor), ('mul', factor, x)):
            check = ('le', debit, y)
            assert scaled_debit(check, []) == ('le', x, ('div', y, factor))
            assert scaled_debit(check, [('le', x, ('lit', MAX // k))]) == check
            guard = ('le', debit, ('lit', MAX))
            assert scaled_debit(guard, []) == guard
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        identities(base, linked, gas)
        if linked:
            trial(base / 'bad', 'Off-by-one threshold',
                  b'contract Bad { external pure scaled(x: Nat) = x * 3 }',
                  fault=wrong_limit, reject=True)
            trial(base / 'static', 'Missing static barrier', STATE, fault=bypass_static, reject=True,
                  reason="unsolved goals")
        for name, raw in [('Wide', WIDE), ('State', STATE), ('Safe', SAFE)]:
            data = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
            if name == 'Safe':
                # Only the explicit MAX - held check needs NOT.
                body = [op for _, op in ops(image.runtime, 0)]
                assert body.count(0x19) == 1 and 0x7f not in body
            print(name, len(init), 'creation bytes,', len(image.runtime), 'runtime bytes', flush=True)
            if gas:
                scenarios = {'Wide': pure(), 'State': state(data), 'Safe': safe()}[name]
                measure(raw, data, image, init, scenarios)
            if linked:
                audit(folder, raw, data, create=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay proofs and negative controls")
    parser.add_argument("--gas", action="store_true", help="run boundary calls on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
