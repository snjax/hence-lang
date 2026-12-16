"""Run with PYTHONPATH=scripts python3 -m backend.test_auto_fields (pinned Anvil)."""
from copy import deepcopy

from auto_tune import sandbox, send
from verify_auto import parse
from backend.auto import compile_ast
from scripts.auto_ast import initial_plan
from scripts.inventory_boot import creation


SOURCE = b"""
contract Tickets {
  entity Wallet(owner: address) { points: Nat used: Nat }
  state last, previous: Nat

  external sample(who: Wallet, amount: Nat) {
    let user = Wallet(msg.sender)
    if 0 < amount { user.points = amount }
    return who.points
  }

  external reset(who: Wallet, amount: Nat) {
    let user = Wallet(msg.sender)
    user.points = amount
    user.used = who.points
    last = who.points
    previous = user.points
    return who.points
  }

  external swap(who: Wallet) {
    let user = Wallet(msg.sender)
    if who != user {
      user.points = who.points
      who.points = user.points
    }
  }

  external exchange(who: Wallet) {
    let user = Wallet(msg.sender)
    require user != who
    user.points = who.points
    who.points = user.points
  }
}
"""


VOUCHERS = b"""
contract Vouchers {
  entity Holder(owner: address) { units: Nat }
  state issued: Nat
  error Missing(Nat)
  event Moved(indexed address, indexed address, Nat)

  external issue(n: Nat) {
    let user = Holder(msg.sender)
    require n <= (2^256 - 1) - issued
    issued += n
    user.units += n
  }

  external pay(to: Holder, n: Nat) {
    let user = Holder(msg.sender)
    require n <= user.units else Missing(n)
    user.units -= n
    to.units += n
    emit Moved(user, to, n)
  }

  external send(to: Holder, n: Nat) {
    let user = Holder(msg.sender)
    to.units += n
    user.units -= n
  }
}
"""


def reject(data, expected):
    try:
        compile_ast(data)
    except ValueError as err:
        assert expected in str(err), err
    else:
        raise AssertionError(f"expected compilation failure: {expected}")


def deploy(rpc, data, image):
    spec = data["ast"]["contract"]
    boot = creation(initial_plan(spec, image.slots), image.slots, image.runtime, reject=image.reject)
    tags = dict(zip((m["name"] for m in spec["methods"]), data["selectors"], strict=True))
    users = rpc.call("eth_accounts")[:3]
    _, address, result = send(rpc, {"from": users[0], "gas": hex(500000), "data": "0x" + boot.hex()})
    assert result["output"] == "0x" + image.runtime.hex()

    def check(method, *args, caller=users[0], value=None, error=None, event=None):
        calldata = f"0x{tags[method]:08x}" + "".join(f"{arg:064x}" for arg in args)
        _, _, out = send(rpc, {"from": caller, "to": address, "gas": hex(300000), "data": calldata})
        assert out["result"] == ("revert" if error is not None else "success")
        assert out["output"] == (error if error is not None else "0x" if value is None else f"0x{value:064x}")
        if event:
            topics, word = event
            assert out["logs"] == [dict(address=address, topics=[f"0x{t:064x}" for t in topics],
                                        data=f"0x{word:064x}")]
        else:
            assert not out["logs"]

    def read(*keys):
        return [int(rpc.call("eth_getStorageAt", address, f"0x{k:064x}", "latest"), 16) for k in keys]

    return users, check, read


def main():
    data = parse(SOURCE)
    image = compile_ast(data)
    assert image.slots == {"last": 0, "previous": 1}
    # No unbounded integer may index a bank. Nor may two simultaneous
    # writes depend on unproved separation of their dynamic keys.
    dirty = deepcopy(data)
    dirty["ast"]["contract"]["methods"][0]["inputs"][0] = "uint"
    reject(dirty, "invalid field owner")
    reject(parse(SOURCE.replace(b"require user != who", b"")), "may alias")
    reject(parse(SOURCE.replace(b"if who != user", b"if who == user")), "may alias")

    with sandbox() as (rpc, _, _):
        (alice, bob, _), check, read = deploy(rpc, data, image)
        a, b = int(alice, 16), int(bob, 16)

        def state():
            return read((1 << 160) + a, (1 << 160) + b, (2 << 160) + a, (2 << 160) + b, 0, 1)

        # The guard leaves amount live. Storing it immediately would be
        # cheaper, but would invalidate the subsequent read for who == user.
        # Test that path and the four-write fallback with both address cases.
        assert state() == [0] * 6
        check("sample", a, 123, value=0)
        check("sample", a, 0, value=123)
        check("sample", a, 201, value=123)
        check("sample", a, 67, caller=bob, value=201)
        check("reset", b, 42, value=67)
        assert state() == [42, 67, 67, 0, 67, 201]
        check("reset", a, 80, value=42)
        assert state() == [80, 67, 42, 0, 42, 42]
        check("sample", b + (1 << 160), 100, error="0x")
        check("swap", a)
        check("exchange", a, error="0x")
        assert state() == [80, 67, 42, 0, 42, 42]
        check("swap", b)
        assert state() == [67, 80, 42, 0, 42, 42]
        check("exchange", b)
        assert state() == [80, 67, 42, 0, 42, 42]
    print(f"Address fields: {len(image.runtime)} byte runtime, 11 calls, 3 rejected programs")


def transfers():
    data = parse(VOUCHERS)
    image = compile_ast(data)
    with sandbox() as (rpc, _, _):
        (alice, bob, _), check, read = deploy(rpc, data, image)
        a, b = int(alice, 16), int(bob, 16)

        def state():
            return read((1 << 160) + a, (1 << 160) + b, 0)

        def pay(to, n, error=None):
            event = ([data["eventTags"][0], a, to], n) if error is None else None
            check("pay", to, n, error=error, event=event)

        def missing(n):
            return f"0x{data['errorTags'][0]:08x}{n:064x}"

        pay(a, 0)
        pay(a, 1, error=missing(1))
        check("send", a, 1, error="0x")
        assert state() == [0, 0, 0]
        check("issue", 17)
        pay(a, 17)
        pay(a, 18, error=missing(18))
        pay(b, 18, error=missing(18))
        assert state() == [17, 0, 17]
        pay(b, 7)
        check("send", b, 7, caller=bob)
        check("send", b, 8, caller=bob, error="0x")
        assert state() == [10, 7, 17]
        check("send", a, 7, caller=bob)
        maximum = 2**256 - 1
        check("issue", maximum - 17)
        pay(a, maximum)
        check("send", a, maximum)
        assert state() == [maximum, 0, maximum]
        pay(b, maximum)
        assert state() == [0, maximum, maximum]
    print(f"Alias-aware deltas: {len(image.runtime)} byte runtime, 15 calls")


def distribution():
    data = parse(b"""
contract Distribution {
  entity Wallet(owner: address) { credit: Nat }
  external setup(n: Nat) {
    let user = Wallet(msg.sender)
    user.credit = n
  }
  external split(first: Wallet, second: Wallet, x: Nat, y: Nat) {
    let user = Wallet(msg.sender)
    user.credit -= x
    first.credit += x
    user.credit -= y
    second.credit += y
  }
}
""")
    image = compile_ast(data)
    with sandbox() as (rpc, _, _):
        users, check, read = deploy(rpc, data, image)
        a, b, c = [int(user, 16) for user in users]
        keys = [(1 << 160) + owner for owner in (a, b, c)]
        # All five partitions of three owners. Credits cannot fund a
        # second debit even if both destinations coincide with the payer.
        for x, y, expected in [(a, a, [10, 0, 0]), (a, b, [3, 7, 0]), (b, a, [7, 3, 0]),
                               (b, b, [0, 10, 0]), (b, c, [0, 3, 7])]:
            for user, n in zip(users, (10, 0, 0)):
                check("setup", n, caller=user)
            check("split", x, y, 4, 7, error="0x")
            assert read(*keys) == [10, 0, 0]
            check("split", x, y, 3, 7)
            assert read(*keys) == expected
    print(f"Three owners: {len(image.runtime)} byte runtime, 25 calls")


if __name__ == "__main__":
    main()
    transfers()
    distribution()
