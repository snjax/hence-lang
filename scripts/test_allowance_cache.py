"""Run a built Fixed AllowanceCache with an ERC-20 and a callback peer on Cancun.

    python3 scripts/test_allowance_cache.py .work/AllowanceCache
"""
from allowance_fixture import Fixture, standalone
from run import MAX
from scenario import word
from static_forward import create
from backend.generate import Image


def relay(cache, token):
    """Give a contract caller its own approval, distinct from its tx.origin."""
    image = Image()
    image.emit(f"""
        0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE
        32 0 SIZE 0 0 SIZE 4 EQ @client JUMPI
        {token} @send JUMP
        client: DEST {cache}
        send: DEST GAS CALL ISZERO @fail JUMPI RETURNDATASIZE 0 RETURN
        fail: DEST 0 0 REVERT
    """)
    return image.link()


def exercise(rpc, package):
    f = Fixture(rpc, package, live=0, sync=0)
    alice, bob, cache = f.alice, f.bob, f.cache
    router = create(rpc, f.deployer, relay(cache, f.token))
    f.approve(alice, bob, 11)
    f.approve(bob, alice, 12)
    for owner, amount in ((alice, 17), (bob, MAX), (router, 301)):
        f.approve(owner, cache, amount, origin=alice if owner == router else None)
        # The cache never approves anyone, so the reverse pair is always zero.
        f.allowance(cache, owner, 0)
    prior = 0
    for actor, amount in ((alice, 17), (bob, MAX), (router, 301), (alice, 17), (alice, 0), (bob, MAX)):
        if not amount:
            f.approve(alice, cache, 0)
        for name in ("live", "sync"):
            # The trailing bytes try to supply different arguments to a zero-argument method.
            tail = word(MAX)+word(alice) if actor == bob else ""
            assert not f.invoke(actor, name, (), (actor, cache), "0x"+word(amount),
                                origin=alice if actor == router else None, tail=tail)
            if name == "sync":
                prior = amount
            f.check(prior)
            f.allowance(actor, cache, amount)
    f.allowance(alice, bob, 11)
    f.allowance(bob, alice, 12)
    for name in ("stored", "live", "sync"):
        f.reject(f.tags[name][:-2])
        f.reject(f.tags[name], value=1)
    f.reject("0xffffffff")
    f.check(prior)
    f.callbacks(owner=bob, live=(), sync=())
    print("AllowanceCache Cancun OK: real ERC-20, 3 callers, 12 allowance calls, 14 callbacks")


if __name__ == "__main__":
    standalone(exercise, __doc__)
