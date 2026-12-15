"""Check a built Fixed Collection package on a private Cancun Anvil.

    python3 scripts/test_fixed_collection.py .work/Collection
"""
from allowance_fixture import encode, standalone
from fixed_token_fixture import TRUE, TokenFixture, check_call
from run import MAX, execute
from scenario import word
from static_forward import create
from backend.generate import Image


def relay(token, client, tags):
    """Approve 20, then collect two amounts in one transaction, atomically."""
    image = Image()
    image.emit(f"""
        {tags['approve']} 0 STORE {client} 32 STORE 20 64 STORE
        32 0 68 28 0 {token} GAS CALL ISZERO @fail JUMPI
        {tags['collect']} 0 STORE 0 LOAD 32 STORE
        0 0 36 28 0 {client} GAS CALL ISZERO @fail JUMPI
        32 LOAD 32 STORE
        0 0 36 28 0 {client} GAS CALL ISZERO @fail JUMPI STOP
        fail: DEST 0 0 REVERT
    """)
    return image.link()


def callback(tags):
    """A 96-byte setup call configures the reply word, byte count and revert bit.

    balanceOf returns the nested stored() result. transferFrom attempts both
    views and a write, then records n in storage and a log before replying.
    """
    image = Image()
    image.emit(f"""
        SIZE 96 EQ @set JUMPI
        {tags['stored']} 0 STORE 32 0 4 28 CALLER 70000 STATICCALL POP
        SIZE 36 EQ @read JUMPI
        {tags['balance']} 0 STORE 0 0 4 28 CALLER 70000 STATICCALL POP
        {tags['collect']} 0 STORE 987 32 STORE 0 0 36 28 0 CALLER 70000 CALL POP
        68 LOAD DUP1 3 SSTORE 0 0 0 LOG2
        0 SLOAD 0 STORE 0 32 STORE 2 SLOAD @fail JUMPI
        1 SLOAD 0 RETURN
        fail: DEST 1 SLOAD 0 REVERT
        read: DEST 2 SLOAD @fail JUMPI 1 SLOAD 0 RETURN
        set: DEST 0 LOAD 0 SSTORE 32 LOAD 1 SSTORE 64 LOAD 2 SSTORE STOP
    """)
    return image.link()


def exercise(rpc, package):
    fixture = TokenFixture(rpc, package, {
        "stored()": ("view", ["uint256"]), "balance()": ("view", ["uint256"]),
        "collect(uint256)": ("nonpayable", []),
    })
    tags, base, token = fixture.tags, fixture.base, fixture.token
    send, event = fixture.send, fixture.event
    deployer, user = rpc.call("eth_accounts")[:2]

    def state(client, peer, last, balance, *, size=32, reverted=False):
        rpc.check([
            ("eth_getStorageAt", [client, "0x0", "latest"], "0x"+word(peer)),
            ("eth_getStorageAt", [client, "0x1", "latest"], "0x"+word(last)),
            ("eth_call", [{"to": client, "data": tags["stored"]}, "latest"], "0x"+word(last)),
        ], "collection")
        ok = not reverted and size == 32
        raw = "0x"+encode((balance, 0))[:2*size]
        child, = send(user, client, tags["balance"], ok=ok, reply=raw if ok else "0x")
        return check_call(child, "STATICCALL", client, peer, tags["balanceOf"]+word(client), raw, not reverted)

    def transfer(frame, client, peer, owner, n, *, ok=True, reply=TRUE):
        payload = tags["transferFrom"]+encode((owner, client, n))
        return check_call(frame, "CALL", client, peer, payload, reply, ok)

    client = fixture.install(deployer, token)
    data = tags["collect"]+word(1)
    for prefix in range(36):
        execute(rpc, dict(base, to=client, data=data[:2+2*prefix]), (False, "0x"))
    for payload in (data, tags["balance"], tags["stored"]):
        execute(rpc, dict(base, to=client, data=payload, value="0x1"), (False, "0x"))
    execute(rpc, dict(base, to=client, data="0xffffffff"), (False, "0x"))

    def balances(owner, left, allowed, held, last):
        assert not state(client, token, last, held)
        rpc.check([("eth_call", [{"to": token, "data": tags[k]+encode(args)}, "latest"], "0x"+word(n))
                   for k, args, n in (("balanceOf", (owner,), left), ("balanceOf", (client,), held),
                                      ("allowance", (owner, client), allowed))], "ERC-20")

    fixture.fund(user, 100)
    held = last = allowed = 0
    balances(user, 100, allowed, held, last)
    for approval, amount in ((None, 1), (70, 13), (None, 58), (200, 88), (MAX, 7), (None, 0)):
        if approval is not None:
            allowed = approval
            fixture.approve(user, client, allowed)
        error = None
        if amount > allowed:
            error = tags["ERC20InsufficientAllowance"]+encode((client, allowed, amount))
        elif amount > 100-held:
            error = tags["ERC20InsufficientBalance"]+encode((user, 100-held, amount))
        payload = tags["collect"]+word(amount)+("cafe" if amount == 13 else "")
        child, = send(user, client, payload, ok=not error,
                      logs=[] if error else [event("Transfer", user, client, amount)])
        assert not transfer(child, client, token, user, amount, ok=not error, reply=error or TRUE)
        if not error:
            held += amount
            last = amount
            if allowed != MAX:
                allowed -= amount
        balances(user, 100-held, allowed, held, last)

    # Failure of the second collection unwinds the first transfer and approval.
    # The second call can succeed only if the first releases its transient guard.
    router = create(rpc, deployer, relay(token, client, tags))
    fixture.fund(router, 20)
    for second, ok in ((16, False), (6, True)):
        logs = [event("Approval", router, client, 20), event("Transfer", router, client, 5),
                event("Transfer", router, client, second)]
        approved, first, again = send(user, router, "0x"+encode((5, second)), ok=ok, logs=logs if ok else [])
        assert not check_call(approved, "CALL", router, token, tags["approve"]+encode((client, 20)), TRUE)
        for frame, n, success in ((first, 5, True), (again, second, ok)):
            child, = check_call(frame, "CALL", router, client, tags["collect"]+word(n), ok=success)
            result = TRUE if success else tags["ERC20InsufficientAllowance"]+encode((client, 15, n))
            assert not transfer(child, client, token, router, n, ok=success, reply=result)
        if ok:
            balances(router, 9, 9, held+11, 6)
        else:
            balances(router, 20, 0, held, last)

    peer = create(rpc, deployer, callback(tags))
    probe = fixture.install(deployer, peer)
    last = 0
    modes = [(1, 32, False), (0, 32, False), (2, 32, False), (257, 32, False), (MAX, 32, False),
             (1, 0, False), (256, 31, False), (1, 33, False), (1, 64, False), (1, 32, True), (1, 32, False)]
    for n, (value, size, reverted) in enumerate(modes, 40):
        execute(rpc, dict(base, to=peer, data="0x"+encode((value, size, reverted))), (True, "0x"))
        result = "0x"+encode((value, 0))[:2*size]
        ok = not reverted and result == TRUE
        # Even a successful child must lose its own log and write on a bad reply.
        log = dict(address=peer, topics=["0x"+word(0), "0x"+word(n)], data="0x")
        child, = send(user, probe, tags["collect"]+word(n), ok=ok, logs=[log] if ok else [])
        stored, balance, write = transfer(child, probe, peer, user, n, ok=not reverted, reply=result)
        for frame, kind, payload in ((stored, "STATICCALL", tags["stored"]), (balance, "STATICCALL", tags["balance"]),
                                     (write, "CALL", tags["collect"]+word(987))):
            assert not check_call(frame, kind, peer, probe, payload, ok=False)
        if ok:
            last = n
        assert rpc.call("eth_getStorageAt", peer, "0x3", "latest") == "0x"+word(last)
        nested, = state(probe, peer, last, last, size=size, reverted=reverted)
        assert not check_call(nested, "STATICCALL", peer, probe, tags["stored"], "0x"+word(last))
    print("Collection Cancun OK: real ERC-20, paired calls, rollback, strict true and nested reads/writes")


if __name__ == "__main__":
    standalone(exercise, __doc__)
