"""Share accounting, full-width local solutions and wrong-rounding controls."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_fullmath
from auto_tune import GAS, sandbox, send
from test_affine import compile_ast
from backend.auto import local_divisions, simplify_bias
from test_auto import WORK, auto, checked_image, parse, sample, trial
from test_property import rejected
from verify_auto import audit

MAX = 2**256 - 1
QUOTE = b"""contract Quote {
  state assets, issued, burned: UInt
  constructor() { assets = 17 issued = 5 }
  external quote(out: UInt) where out <= assets {
    invariant burned * assets >= out * issued
    burned = min ?
  }
  external view cost() = burned
}"""


def full_width(source):
    # Keep the two exits, drop issuance and its economic caps. Start with
    # one owner at the edge of the ABI range. Both products need 512 bits.
    head, rest = source.split(b"  const cap")
    _, rest = rest.split(b"  constructor()")
    init, rest = rest.split(b"  external mint")
    _, exits = rest.split(b"  external withdraw")
    init = init.replace(b"= 17", f"= {MAX}".encode()).replace(b"= 5", f"= {MAX-6}".encode())
    return (head + b"  invariant sum(Member.units) = issued\n  constructor()" + init
            + b"  external withdraw" + exits)


def deploy_ledger(rpc, folder, data):
    sender, guest = rpc.call("eth_accounts")[:2]
    tx = {"from": sender, "gas": hex(GAS), "data": (folder / "creation.hex").read_text().strip()}
    _, address, init = send(rpc, tx)
    runtime = (folder / "runtime.hex").read_text().strip()
    assert init["output"] == rpc.call("eth_getCode", address, "latest") == runtime
    methods = [m for m in data["abi"] if m["type"] == "function"]
    selectors = {m["name"]: tag for m, tag in zip(methods, data["selectors"], strict=True)}
    writes = {m["name"] for m in methods if m["stateMutability"] not in ("view", "pure")}

    def call(name, *args, expected=None, caller=sender, suffix=""):
        payload = f"0x{selectors[name]:08x}" + "".join(f"{v:064x}" for v in args) + suffix
        req = {"from": caller, "to": address, "gas": hex(GAS), "data": payload}
        if name in writes:
            _, _, result = send(rpc, req)
            got = result["result"] == "success", result["output"]
        else:
            got = rpc.query(req)
        output = "0x" if expected in (None, ()) else f"0x{expected:064x}"
        assert got == (expected is not None, output), (name, args, got, expected)

    return address, sender, guest, call


def deploy(rpc, folder, data):
    address, sender, guest, call = deploy_ledger(rpc, folder, data)

    def balances(assets, owner_units, guest_units):
        call("totalAssets", expected=assets)
        call("totalUnits", expected=owner_units + guest_units)
        call("balanceOf", int(sender, 16), expected=owner_units)
        call("balanceOf", int(guest, 16), expected=guest_units)

    return address, guest, call, balances


def ledger(rpc, folder, data, image):
    _, guest, call, balances = deploy(rpc, folder, data)
    balances(17, 5, 0)
    call("withdraw", 16)  # Partial withdrawal cannot leave an unowned reserve.
    call("mint", 2, 6, caller=guest)
    call("mint", MAX, MAX, caller=guest)
    balances(17, 5, 0)
    call("mint", 2, 7, caller=guest, expected=7)
    balances(24, 5, 2)
    call("withdraw", 7, caller=guest)
    balances(24, 5, 2)
    call("withdraw", 3, caller=guest, expected=1, suffix="cafe")
    balances(21, 5, 1)
    call("redeem", 1, caller=guest, expected=3)
    balances(18, 5, 0)
    call("redeem", 5, expected=18)
    balances(0, 0, 0)
    call("mint", 1, MAX)
    balances(0, 0, 0)


def wide(rpc, folder, data, image):
    _, guest, call, balances = deploy(rpc, folder, data)
    assets, units = MAX, MAX - 6
    balances(assets, units, 0)
    out = (1 << 255) + 11
    cost = (out * units + assets - 1) // assets
    assert (out * units).bit_length() == 512 and out * units % assets
    call("withdraw", out, caller=guest)
    balances(assets, units, 0)
    call("withdraw", out, expected=cost)
    balances(assets - out, units - cost, 0)
    # Use a fresh deployment for the independent floor case.
    _, _, call, balances = deploy(rpc, folder, data)
    payout = out * assets // units
    assert (out * assets).bit_length() == 512 and out * assets % units
    call("redeem", out, expected=payout)
    balances(assets - payout, units - out, 0)


def quote(rpc, folder, data, image):
    address, _, call, _ = deploy(rpc, folder, data)
    cost = 0
    for assets, issued, out in [(17, 5, 4), (MAX, MAX, MAX), (0, 5, 0)]:
        for name, value in (("assets", assets), ("issued", issued)):
            rpc.call("anvil_setStorageAt", address, f"0x{image.slots[name]:064x}", f"0x{value:064x}")
        call("quote", out, expected=() if assets else None)
        if assets:
            cost = (out * issued + assets - 1) // assets
        call("cost", expected=cost)


CEILING = b"""contract Exit {
  state cost: UInt
  external charge(n: UInt, d: UInt) where n <= 100 && d <= 100 {
    let c = min ? { c * d >= n }
    cost = c
  }
  external view amount() = cost
}"""


def ceiling(rpc, folder, data, image):
    _, _, _, call = deploy_ledger(rpc, folder, data)
    last = 0
    for n, d in [(7, 3), (0, 0), (1, 0), (0, 7), (9, 3), (100, 99)]:
        call("charge", n, d, expected=() if d else None)
        if d:
            last = (n + d - 1) // d
        call("amount", expected=last)


MINT = b"""contract Mint {
  state assets, issued: UInt
  const cap = 1000000
  invariant assets <= cap
  invariant issued <= cap
  constructor() { assets = 3 issued = 2 }
  external mint(n: UInt, limit: UInt) {
    require n > 0 && n <= cap - issued
    let due = min ? { due * issued >= n * assets }
    require due <= limit && due <= cap - assets
    issued += n
    assets += due
    return due
  }
  external view totalAssets() = assets
  external view totalSupply() = issued
}"""
REORDERED_MINT = MINT.replace(b"assets, issued:", b"issued, assets:").replace(b"n * assets", b"assets * n")
MINT_WITHOUT_LIMIT = MINT.replace(b", limit: UInt", b"").replace(b"due <= limit && ", b"")


def mint(rpc, folder, data, image):
    _, _, _, call = deploy_ledger(rpc, folder, data)
    has_limit = len(next(m["inputs"] for m in data["abi"] if m.get("name") == "mint")) == 2
    assets, issued = 3, 2
    cases = [(0, 99), (1, 2), (3, 5), (999_994, MAX), (599_994, MAX), (1, MAX), (MAX, MAX)]
    if has_limit:
        cases.insert(1, (1, 1))
    for n, limit in cases:
        due = (n * assets + issued - 1) // issued
        accept = 0 < n <= 1_000_000 - issued and due <= 1_000_000 - assets and (not has_limit or due <= limit)
        args = (n, limit) if has_limit else (n,)
        call("mint", *args, expected=due if accept else None)
        if accept:
            assets += due
            issued += n
        call("totalAssets", expected=assets)
        call("totalSupply", expected=issued)
    assert (assets, issued) == (1_000_000, 600_000)


CREDIT = b"""contract Credit {
  state total: uint256
  external credit(x: UInt, y: UInt, d: UInt) {
    total += x * y / d
  }
}"""
CEIL_CREDIT = CREDIT.replace(b"total += x * y / d", b"""let n = min ? { n * d >= x * y }
    total = n + total""")
RAW_CREDIT = CREDIT.replace(b": uint256", b": UInt")
GUARDED_CREDIT = RAW_CREDIT.replace(b"total += x * y / d", b"""let n = max ? { n * d <= x * y }
    require n <= 2^256 - 1 - total
    total += n""")
REVERSED_CREDIT = GUARDED_CREDIT.replace(b"n <= 2^256 - 1 - total", b"total <= 2^256 - 1 - n")


def credit(rpc, folder, data, image, *, up=False):
    address, _, _, call = deploy_ledger(rpc, folder, data)
    total, half = 0, 1 << 128
    first = half if up else half - 1
    slot = f"0x{image.slots['total']:064x}"
    # The first nonzero quotient is 2^256 with a zero low word. The
    # inexact division fits, then the sum alone overflows. The final
    # fraction is MAX + 1/(MAX-2), so rounding up carries into bit 256.
    for x, y, d in [(half, half, 0), (half, half, 1), (half, half, half + 1),
                    (MAX, MAX, MAX), (MAX - first, MAX, MAX),
                    (1, 1, 1), (0, MAX, 1), (MAX-1, MAX-1, MAX-2)]:
        value = total + (x*y + (d-1 if up else 0)) // d if d else MAX + 1
        call("credit", x, y, d, expected=() if value <= MAX else None)
        if value <= MAX:
            total = value
        assert int(rpc.call("eth_getStorageAt", address, slot, "latest"), 16) == total
    assert total == MAX


def ceil_credit(rpc, folder, data, image):
    credit(rpc, folder, data, image, up=True)


def guard_order():
    # A later condition cannot justify a one-word result inside an earlier guard.
    x, y, d = ("arg", 0), ("arg", 1), ("arg", 2)
    n = "mul", x, y
    bound = "le", x, d
    for den in (d, ("add", x, d)):
        positive = "le", ("lit", 1), ("add", n, den)
        nonzero = "ne", den, ("lit", 0)
        assert simplify_bias({positive: None, nonzero: None}) == {nonzero: None}
        for tests in ({positive: 1, nonzero: None}, {positive: None, nonzero: 2},
                      {positive: None, bound: 3, nonzero: None},
                      {positive: None, ("ne", x, ("lit", 0)): None}):
            assert simplify_bias(tests) == tests
    for numerator in (n, ("sub", ("add", n, d), ("lit", 1))):
        q = "div", numerator, d
        price = "le", q, ("arg", 3)
        assert q not in local_divisions([], [price, bound], [q])
        assert q in local_divisions([], [bound, price], [q])


def main(linked, gas):
    WORK.mkdir(exist_ok=True)
    guard_order()
    raw = sample("ShareLedger")
    wrong = QUOTE.replace(b"min ?", b"max ?").replace(b">=", b"<=")
    for bad in (b"burned * burned", b"burned * 0"):
        invalid = QUOTE.replace(b"burned * assets", bad)
        rejected(lambda: parse(invalid), "invalid dsl")
    interval = QUOTE.replace(b"invariant burned * assets >= out * issued\n    burned = min ?",
                             b"require assets > 0\n    burned = ? { out * issued <= burned * assets"
                             b" && burned * assets < out * issued + assets }")
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        for name, source, test in (("ceiling", CEILING, ceiling), ("quote", QUOTE, quote),
                                   ("mint", MINT_WITHOUT_LIMIT, mint), ("reordered", REORDERED_MINT, mint),
                                   ("limit", MINT, mint),
                                   ("credit", CREDIT, credit), ("ceil-credit", CEIL_CREDIT, ceil_credit),
                                   ("guarded", GUARDED_CREDIT, credit), ("reversed", REVERSED_CREDIT, credit),
                                   ("ledger", raw, ledger),
                                   ("wide", full_width(raw), wide)):
            folder = base / name
            folder.mkdir()
            data = parse(source)
            auto.prepare(folder, source, data)
            image = checked_image(folder, data)
            assert not image.wide
            print(name, len(image.runtime), "runtime bytes", flush=True)
            if test is quote:
                assert image.runtime == compile_ast(parse(interval)).runtime
                assert image.runtime != compile_ast(parse(wrong)).runtime
            if test in (credit, ceil_credit):
                assert auto_fullmath.block(True, round_up=test is ceil_credit) in image.runtime
            if gas:
                with sandbox() as (rpc, _, _):
                    test(rpc, folder, data, image)
            if linked:
                audit(folder, source, data, create=True)
        if linked:
            trial(base / "wrong", "Undercharged burn", QUOTE, candidate=wrong, reject=True)
            floor = MINT.replace(b"min ?", b"max ?").replace(b">=", b"<=")
            trial(base / "undercharge", "Undercharged mint", MINT, candidate=floor, reject=True)
            trial(base / "unbounded", "Spurious guard on UInt state", RAW_CREDIT,
                  candidate=CREDIT, reject=True, reason="unsolved goals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true", help="verify packages and wrong-rounding control")
    parser.add_argument("--gas", action="store_true", help="exercise actual transactions on pinned Anvil")
    args = parser.parse_args()
    main(args.linked, args.gas)
