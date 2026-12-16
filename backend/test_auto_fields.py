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


def reject(data, expected):
    try:
        compile_ast(data)
    except ValueError as err:
        assert expected in str(err), err
    else:
        raise AssertionError(f"expected compilation failure: {expected}")


def main():
    data = parse(SOURCE)
    spec = data["ast"]["contract"]
    image = compile_ast(data)
    assert image.slots == {"last": 0, "previous": 1}
    # No unbounded integer may index a bank. Nor may two simultaneous
    # writes depend on unproved separation of their dynamic keys.
    dirty = deepcopy(data)
    dirty["ast"]["contract"]["methods"][0]["inputs"][0] = "uint"
    reject(dirty, "invalid field owner")
    reject(parse(SOURCE.replace(b"require user != who", b"")), "may alias")
    reject(parse(SOURCE.replace(b"if who != user", b"if who == user")), "may alias")

    boot = creation(initial_plan(spec, image.slots), image.slots, image.runtime, reject=image.reject)
    tags = dict(zip((m["name"] for m in spec["methods"]), data["selectors"], strict=True))
    with sandbox() as (rpc, _, _):
        alice, bob = rpc.call("eth_accounts")[:2]
        a, b = int(alice, 16), int(bob, 16)
        _, address, result = send(rpc, {"from": alice, "gas": hex(300000), "data": "0x" + boot.hex()})
        assert result["output"] == "0x" + image.runtime.hex()

        def check(method, *args, caller=alice, value=None, revert=False):
            calldata = f"0x{tags[method]:08x}" + "".join(f"{arg:064x}" for arg in args)
            _, _, out = send(rpc, {"from": caller, "to": address, "gas": hex(300000), "data": calldata})
            assert out["result"] == ("revert" if revert else "success")
            assert out["output"] == ("0x" if value is None else f"0x{value:064x}")

        def state():
            keys = [(1 << 160) + a, (1 << 160) + b, (2 << 160) + a, (2 << 160) + b, 0, 1]
            return [int(rpc.call("eth_getStorageAt", address, f"0x{k:064x}", "latest"), 16) for k in keys]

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
        check("sample", b + (1 << 160), 100, revert=True)
        check("swap", a)
        check("exchange", a, revert=True)
        assert state() == [80, 67, 42, 0, 42, 42]
        check("swap", b)
        assert state() == [67, 80, 42, 0, 42, 42]
        check("exchange", b)
        assert state() == [80, 67, 42, 0, 42, 42]
    print(f"Address fields: {len(image.runtime)} byte runtime, 11 calls, 3 rejected programs")


if __name__ == "__main__":
    main()
