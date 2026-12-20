"""Exercise the two-word ABI, code generation, physical layout and certificate."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_fullmath
import auto_layouts
import auto_pack
import auto_tune
import auto_upgrade
import auto_workload
from auto_bounds import Hints
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit, obj

BASE = 1 << 256
MAX = BASE - 1
SIGNATURE = "quote((uint256,uint256),(uint256,uint256))"
SELECTOR = 0x69b8c595  # cast sig 'quote((uint256,uint256),(uint256,uint256))'
GROSS = b"""contract Gross {
  state notional: UInt
  external quote(quantity: UInt@uint256, price: UInt) {
    notional = quantity * price
  }
  external view normalized() = notional
}
"""
RAISE = b"""contract Raise {
  state previous: UInt
  invariant previous < 2^512
  external bid(amount: UInt@{uint256,uint256}) where amount > previous {
    previous = amount
  }
}
"""
READ = b"""contract Read {
  external pure read(amount: UInt@{uint256,uint256}, who: address) = amount
}
"""


def unit():
    t = {"type": "uint256"}
    types = [{"type": "tuple", "components": [t, t]}]*2
    assert "quote" + auto_workload.canonical(types) == SIGNATURE
    assert auto_workload.arguments(types, [[1, MAX], [0, 2]], []) == f"{1:064x}{MAX:064x}{0:064x}{2:064x}"
    for invalid in ([1, 2, 3, 4], [[1, 2], [3]], [[0, 1], [BASE, 0]], [[-1, 0], [0, 1]]):
        try:
            auto_workload.arguments(types, invalid, [])
        except ValueError:
            continue
        raise AssertionError("accepted malformed ABI arguments")
    source = b"stub"
    parsed = dict(abi=[dict(type="function", name="quote", inputs=types)], selectors=[SELECTOR])
    generated = auto_workload.decode(auto_layouts.samples(source, parsed), parsed, [], source)
    assert [c["input"] for c in generated["calls"].values()] == [
        f"0x{SELECTOR:08x}"+f"{i:064x}"*4 for i in (0, 1)]
    for bad in ({}, {"x": 0}, {"x": 1, "y": 1}, {"z": 1}, {"x": 256}, {"x": False}):
        try:
            auto_pack.read_wide({"slots": {"x": 0, "y": 2}, "wide": bad}, ())
        except ValueError:
            continue
        raise AssertionError("accepted invalid high-word slot")
    assert auto_fullmath.block(True) != auto_fullmath.block(False)
    # Generating a full-width quotient must leave ordinary DIV hints available.
    hints = Hints({"invariants": []}, {"inputs": ["uint", "uint"], "body": []}, {}, ("x", "y").__getitem__)
    hints.inferred = True
    list(hints.add(1, 2, "x", "y", "xy"))
    assert any("rounded" in line for line in hints.add(2, 4, "xy", "x", "q"))


def on_chain(raw, data, image, init, cases):
    with auto_tune.sandbox() as (rpc, _, _):
        users = rpc.call("eth_accounts")[:10]
        workload = auto_workload.decode(obj(dict(version=1, calls=[c for c, _ in cases])), data, users, raw)
        obs, gas = auto_tune.measure(rpc, users, workload, init, image)
        for (_, expected), trace in zip(cases, obs["calls"].values(), strict=True):
            assert trace["state"]["fields"] == expected
        print(data["ast"]["contract"]["name"], gas)


def bid_cases():
    accepted = 0
    for x, y in [(0, 0), (MAX, BASE), (BASE, MAX), (BASE, BASE), (BASE+1, BASE),
                 (BASE+5, BASE+6), (BASE**2-1, BASE**2-1), (0, MAX)]:
        args = [list(divmod(n, BASE)) for n in (x, y)]
        ok = 0 < y and x <= y
        if ok:
            accepted = x
        state = dict(accepted=accepted)
        yield dict(method=SIGNATURE, args=args, expect="success" if ok else "revert"), state
        fits = accepted < BASE
        yield dict(method="normalized", args=[], expect="success" if fits else "revert",
                   output=f"0x{accepted:064x}" if fits else "0x"), state
    request = f"0x{SELECTOR:08x}{1:064x}{7:064x}{2:064x}{0:064x}"
    yield dict(input=request[:-2], expect="revert"), state
    yield dict(input=request+"deadbeef", expect="success"), dict(accepted=BASE+7)


def raise_cases():
    previous = 0
    for x in (0, MAX, BASE, MAX, BASE, BASE+1, BASE**2-1):
        ok = x > previous
        previous = max(previous, x)
        yield (dict(method="bid", args=[list(divmod(x, BASE))], expect="success" if ok else "revert"),
               dict(previous=previous))


def read_cases():
    for hi, owner, ok in [(0, 2**160-1, True), (0, 2**160, False), (1, 0, False)]:
        yield dict(input=f"0xdb4446d7{hi:064x}{MAX:064x}{owner:064x}",
                   expect="success" if ok else "revert", output=f"0x{MAX:064x}" if ok else "0x"), {}


def swapped(image):
    # Swap only the two calldata offsets used for the actual writes.
    tail = bytes.fromhex("6004356024355f55600155")
    assert image.runtime.endswith(tail)
    image.runtime = image.runtime[:-len(tail)] + bytes.fromhex("6024356004355f55600155")


def product_upgrade(tmp, gas):
    first, second = tmp/"v1", tmp/"v2"
    later = GROSS.replace(b"state notional:", b"state nonce, notional:").replace(
        b"  external quote", b"  external update(n: UInt) { nonce = n }\n  external quote")
    for folder, source in ((first, GROSS), (second, later)):
        data = parse(source)
        folder.mkdir()
        auto.prepare(folder, source, data, pinned=auto.previous(first) if folder == second else None)
        image = checked_image(folder, data)
        assert image.slots["notional"] == 0 and image.wide == {"notional": 1}
        if folder == second:
            assert image.slots["nonce"] == 2
        if gas and folder == first:
            cases = [(dict(method="quote", args=[x, y], expect="success"), dict(notional=x*y))
                     for x, y in [(MAX, MAX), (MAX, 0), (2**128, 2**128), (3, 7)]]
            on_chain(source, data, image, literal(folder, "creation.hex", 49152), cases)
        audit(folder, source, data, create=True)
    auto_upgrade.upgrade(first/"source.hence", first, second/"source.hence", second, keep_abi=True)


def input_widths(tmp):
    plain = GROSS.replace(b"@uint256", b"")
    assert parse(plain) == parse(GROSS)
    wide = plain.replace(b": UInt,", b": UInt@{uint256,uint256},").replace(
        b": UInt)", b": UInt@{uint256,uint256})")
    parsed = parse(wide)
    try:
        auto.prepare(tmp, wide, parsed)
    except ValueError as exc:
        assert "cannot yet multiply two 512-bit inputs" in str(exc), exc
    else:
        raise AssertionError("unsupported product lowered without a full-width implementation")


def linked(gas):
    raw = sample("WideBid")
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        product_upgrade(Path(tmp), gas)
        for name, source, cases in (("bid", raw, bid_cases), ("raise", RAISE, raise_cases),
                                   ("read", READ, read_cases)):
            data = parse(source)
            folder = Path(tmp)/name
            folder.mkdir()
            if name == "raise":
                assert parse(source.replace(b"2^512", str(BASE**2).encode()))["ast"] == data["ast"]
                try:
                    parse(source.replace(b"2^512", b"2^20480"))
                except SystemExit as exc:
                    assert "literal power out of range" in str(exc), exc
                else:
                    raise AssertionError("accepted a power above the constant folding budget")
            auto.prepare(folder, source, data)
            image = checked_image(folder, data)
            if name == "bid":
                assert data["selectors"][0] == SELECTOR
                assert "quote" + auto_workload.canonical(data["abi"][0]["inputs"]) == SIGNATURE
                assert image.wide == {"accepted": 1}
            if gas:
                on_chain(source, data, image, literal(folder, "creation.hex", 49152), list(cases()))
            audit(folder, source, data, create=True, gas=gas)
        trial(Path(tmp)/"swapped", "reversed ABI words", raw, fault=swapped, reject=True)
        input_widths(Path(tmp))
        for wire in (b"uint512", b"{uint256}", b"{uint128,uint256}", b"{uint256,uint256,uint256}"):
            try:
                parse(READ.replace(b"{uint256,uint256}", wire))
            except SystemExit as exc:
                assert "expected uint256 or {uint256,uint256}" in str(exc), exc
            else:
                raise AssertionError(f"accepted {wire!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    parser.add_argument("--gas", action="store_true")
    args = parser.parse_args()
    unit()
    if args.linked or args.gas:
        linked(args.gas)
