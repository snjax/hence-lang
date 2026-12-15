"""Run a built Fixed AllowanceQuery on Cancun, including ABI boundary checks.

    python3 scripts/test_allowance_query.py .work/AllowanceQuery
"""
from allowance_fixture import Fixture, encode, standalone
from run import MAX
from scenario import word


def exercise(rpc, package):
    f = Fixture(rpc, package, live=2, sync=1)
    alice, bob, cache = f.alice, f.bob, f.cache
    f.approve(alice, bob, 11)
    f.approve(bob, alice, 12)
    f.approve(alice, cache, 71)
    f.approve(bob, cache, MAX)
    saved = 0

    def live(owner, spender, amount, *, tail=""):
        pair = (owner, spender)
        f.allowance(owner, spender, amount)
        assert not f.invoke(f.deployer, "live", pair, pair, "0x"+word(amount), tail=tail)
        f.check(saved)

    def sync(sender, owner, amount, *, tail=""):
        nonlocal saved
        assert sender != owner
        assert not f.invoke(sender, "sync", (owner,), (owner, cache), "0x"+word(amount), tail=tail)
        saved = amount
        f.check(saved)
        f.allowance(owner, cache, amount)

    # Unequal reverse approvals distinguish both argument order and address source.
    live(alice, bob, 11)
    live(bob, alice, 12, tail="ff")
    sync(bob, alice, 71)
    live(bob, cache, MAX, tail=word(MAX)+word(alice))
    live(cache, bob, 0)
    sync(alice, bob, MAX, tail=word(alice)+word(MAX)+"ff")
    live(0, (1 << 160)-1, 0)
    live((1 << 160)-1, 0, 0)
    f.approve(alice, cache, 99)
    live(alice, cache, 99)
    sync(bob, alice, 99)

    # Every strict prefix and both edges of the forbidden high bits must
    # revert before STATICCALL, even with an otherwise well-formed suffix.
    for name, args in (("live", (alice, bob)), ("sync", (alice,)), ("stored", ())):
        data = f.tags[name]+encode(args)
        f.reject(data, value=1)
        for end in range(2, len(data), 2):
            f.reject(data[:end])
        for index, addr in enumerate(args):
            for bit, tail in ((160, ""), (255, "ff")):
                dirty = list(args)
                dirty[index] = int(addr, 16) | (1 << bit)
                f.reject(f.tags[name]+encode(dirty)+tail)
        f.check(saved)
    f.reject("0xffffffff"+word(alice)+word(bob))
    f.check(saved)
    f.approve(alice, cache, 0)
    sync(bob, alice, 0)
    f.callbacks(owner=alice, live=(alice, f.deployer), sync=(alice,))
    print("AllowanceQuery Cancun OK: real ERC-20, 11 allowance calls, 108 prefixes, 6 dirty inputs, 14 callbacks")


if __name__ == "__main__":
    standalone(exercise, __doc__)
