"""A solved Nat can feed guards, stores, logs and returns in the same call.

    python3 scripts/test_auto_quotes.py --linked --gas

The tests exercise scalar accounting, not external token settlement.
"""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_tune
import auto_workload
from property_proof import prove
from test_auto import WORK, auto, checked_image, literal, parse, trial
from test_auto_branches import ops
from test_auto_curves import CAP
from test_property import rejected
from verify_auto import evidence, obj

# charge is in thousandths of a token unit. The fee stays in the reserve.
OFFER = b"""contract Offer {
  state x, y: Nat
  const scale = 1000
  const fee = 3
  const net = scale - fee
  const cap = 2^112 - 1
  constructor() { x = 1000000 y = 5000000 }
  invariant 0 < x
  invariant 0 < y
  invariant x <= cap
  invariant y <= cap
  event Trade(indexed address, Nat, Nat, Nat)

  transition sell(a: storage Nat, b: storage Nat, amount: Nat, limit: Nat) {
    require amount <= cap - a
    let k = a * b * scale
    let charge = amount * fee
    let width = a * scale + amount * net
    let kept = ? { k <= width * kept && width * kept < k + width }
    let out = b - kept
    require limit <= out
    a += amount
    b = kept
    emit Trade(msg.sender, amount, out, charge)
    return out
  }

  external sellX(amount: Nat, minOut: Nat) {
    let pay = sell(x, y, amount, minOut)
    return pay
  }
}
"""

PACKING = b"""contract Packing {
  state stock: Nat
  constructor() { stock = 10000 }
  invariant stock <= 10000
  event Packed(Nat, Nat)
  external pack(items: Nat, size: Nat) {
    require items <= stock
    let crates = ? { size * crates <= items && items < size * (crates + 1) }
    let sent = size * crates
    stock -= sent
    emit Packed(sent, crates)
    return crates
  }
}
"""


def sells(fee):
    x, y = 1_000_000, 5_000_000
    for amount, extra in ((0, 0), (1, 1), (17, 0), (1_000_000, 1), (1_000_000, 0),
                          (2**256 - 1, 0), (CAP // 2, 0), (CAP, 1)):
        net = amount * (1000 - fee)
        # Independently round the payout down, not the new reserve up.
        out = net * y // (1000 * x + net)
        minimum = out + extra
        ok = minimum <= out and amount <= CAP - x
        if ok:
            before = x * y
            x, y = x + amount, y - out
            assert before <= x * y
        yield [amount, minimum], out if ok else None, [amount, out, amount * fee], {"x": x, "y": y}


def packages():
    stock = 10_000
    for items, size in ((0, 1), (1, 0), (77, 6), (9929, 5), (9928, 2**256 - 1), (9928, 1)):
        ok = items <= stock and size > 0
        crates = items // size if ok else 0
        sent = size * crates
        stock -= sent
        yield [items, size], crates if ok else None, [sent, crates], {"stock": stock}


def measure(raw, data, image, init, tests):
    tests = list(tests)
    method, = data["ast"]["contract"]["methods"]
    tag, = data["eventTags"]
    calls = [dict(name=f"m{i}", method=method["name"], args=args, sender=2)
             for i, (args, *_) in enumerate(tests)]
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        profile = auto_workload.decode(obj(dict(version=1, calls=calls)), data, users, raw)
        observed, gas = auto_tune.measure(rpc, users, profile, init, image)
    topics = [f"0x{tag:064x}"]
    if len(image.slots) == 2:
        topics.append(f"0x{int(users[2], 16):064x}")
    for i, (args, out, payload, state) in enumerate(tests):
        step = observed["calls"][f"m{i}"]
        assert step["result"] == ("revert" if out is None else "success"), (args, step)
        assert step["state"]["fields"] == state
        assert step["output"] == ("0x" if out is None else f"0x{out:064x}")
        event = dict(address=observed["address"], topics=topics,
                     data="0x" + "".join(f"{v:064x}" for v in payload))
        assert step["logs"] == ([] if out is None else [event]), step
    print(gas, flush=True)


def bad_division(image):
    # Regenerate the constructor too. Failure must reach bytecode checking.
    pc, = [i for i, op in ops(image.runtime, image.starts[0]) if op == 4]
    image.runtime = image.runtime[:pc] + b"\x01" + image.runtime[pc + 1:]


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    for edit in [b"k + width + 1", b"k + kept", b"k + width + kept"]:
        rejected(lambda: parse(OFFER.replace(b"k + width", edit)), "unique floor or ceiling")
    rejected(lambda: parse(PACKING.replace(b"let crates", b"let stock")), "invalid dsl")
    reversed_bound = PACKING.replace(b"size * crates <= items && items < size * (crates + 1)",
                                     b"items < crates * size + size && crates * size <= items")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        if linked:
            trial(base / "wrong", "Wrong quotient opcode", PACKING, fault=bad_division, reject=True)
        for name, raw, scenarios, measure_expr, order in [
            ("Packing", PACKING, packages(), b"stock", "nonincreasing"),
            ("Reverse", reversed_bound, packages(), b"stock", "nonincreasing"),
            ("Offer", OFFER, sells(3), b"x * y", "nondecreasing"),
            ("FeeEdit", OFFER.replace(b"fee = 3", b"fee = 5"), sells(5), b"x * y", "nondecreasing")
        ]:
            data = parse(raw)
            folder = base / name
            folder.mkdir()
            auto.prepare(folder, raw, data)
            image = checked_image(folder, data)
            init = literal(folder, "creation.hex", 49152)
            assert set(image.slots) == ({"x", "y"} if measure_expr == b"x * y" else {"stock"})
            body = [op for _, op in ops(image.runtime, image.starts[0])]
            assert body.count(4) == 1
            if measure_expr == b"x * y":
                # A cap and minOut each need a branch. The interval checks
                # and nonnegative payout are discharged by the compiler.
                assert body.count(0x57) == 2
            print(name, len(init), "creation bytes,", len(image.runtime), "runtime bytes", flush=True)
            if gas:
                measure(raw, data, image, init, scenarios)
            if linked:
                _, _, _, manifest = evidence(folder, raw, data, create=True)
                (folder / "manifest.json").write_bytes(manifest)
                prove(raw, measure_expr, package=folder, order=order)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="replay bytecode and history proofs")
    parser.add_argument("--gas", action="store_true", help="measure execution on Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
