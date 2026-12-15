"""Check Fixed Treasury authorization, ABI and token transfers on Cancun.

    python3 scripts/test_fixed_treasury.py .work/Treasury
"""
from allowance_fixture import encode, standalone
from fixed_token_fixture import TRUE, TokenFixture, check_call
from run import MAX, execute
from scenario import word
from static_forward import create
from backend.generate import Image


def forwarder(client):
    """Forward up to three words, so the manager can be tx.origin but not msg.sender."""
    image = Image()
    image.emit(f"""
        0 LOAD 0 STORE 32 LOAD 32 STORE 64 LOAD 64 STORE
        0 0 SIZE 0 0 {client} GAS CALL ISZERO @fail JUMPI STOP
        fail: DEST 0 0 REVERT
    """)
    return image.link()


def exercise(rpc, package):
    f = TokenFixture(rpc, package, {
        "stored()": ("view", ["uint256"]), "fund(uint256)": ("nonpayable", []),
        "withdraw(uint256)": ("nonpayable", []), "pay(address,uint256)": ("nonpayable", []),
    })
    tags, token = f.tags, f.token
    payer, manager, recipient = rpc.call("eth_accounts")[1:4]
    client = f.install(manager, token)
    boundary = "0x"+"ff"*20
    balances = {client: 0, payer: 0, manager: 0, recipient: 0, boundary: 0}
    last = allowance = 0

    def state():
        rpc.check([
            *(("eth_getStorageAt", [client, hex(i), "latest"], "0x"+word(n))
              for i, n in enumerate((token, manager, last))),
            ("eth_call", [{"to": client, "data": tags["stored"]}, "latest"], "0x"+word(last)),
            ("eth_call", [{"to": token, "data": tags["allowance"]+encode((payer, client))}, "latest"],
             "0x"+word(allowance)),
            *(("eth_call", [{"to": token, "data": tags["balanceOf"]+word(a)}, "latest"], "0x"+word(n))
              for a, n in balances.items()),
        ], "Treasury and ERC-20")

    def action(method, amount, *, dst=None, tail="", error=None):
        """The complete child payload is independent of trailing parent calldata."""
        nonlocal last, allowance
        if method == "fund":
            caller, src, dst = payer, payer, client
            request = tags["transferFrom"]+encode((payer, client, amount))
            args = (amount,)
        else:
            caller, src = manager, client
            args = (dst, amount) if method == "pay" else (amount,)
            dst = dst if method == "pay" else manager
            request = tags["transfer"]+encode((dst, amount))
        logs = [] if error else [f.event("Transfer", src, dst, amount)]
        child, = f.send(caller, client, tags[method]+encode(args)+tail, ok=not error, logs=logs)
        assert not check_call(child, "CALL", client, token, request, error or TRUE, not error)
        if not error:
            balances[src] -= amount
            balances[dst] += amount
            if method == "fund":
                last = amount
                allowance -= amount
        state()

    state()
    f.fund(payer, 100)
    balances[payer] = 100
    f.approve(payer, client, 80)
    allowance = 80
    action("fund", 60, tail=word(manager))
    action("fund", 21, error=tags["ERC20InsufficientAllowance"]+encode((client, 20, 21)))

    # These failures must precede any token invocation, even for the manager.
    fund = tags["fund"]+word(1)
    withdraw = tags["withdraw"]+word(1)
    pay = tags["pay"]+encode((recipient, 1))
    for payload, caller in ((fund, payer), (withdraw, manager), (pay, manager), (tags["stored"], payer)):
        for end in range(2, len(payload), 2):
            assert not f.send(caller, client, payload[:end], ok=False)
        execute(rpc, {**f.base, "from": caller, "to": client, "data": payload, "value": "0x1"}, (False, "0x"))
    for bits in (1 << 160, 1 << 255, MAX ^ ((1 << 160)-1)):
        dirty = tags["pay"]+encode((bits | int(recipient, 16), 1))
        assert not f.send(manager, client, dirty, ok=False)
    assert not f.send(manager, client, "0xffffffff", ok=False)
    state()

    # The funder and the ERC-20 deployer have no spending authority. A manager
    # calling through another contract does not authorize that contract either.
    relay = create(rpc, f.deployer, forwarder(client))
    for payload in (withdraw, pay):
        for caller in (payer, f.deployer, recipient):
            assert not f.send(caller, client, payload, ok=False)
            assert not f.send(caller, client, payload+word(manager), ok=False)
        nested, = f.send(manager, relay, payload, ok=False)
        assert not check_call(nested, "CALL", relay, client, payload, ok=False)
    state()

    action("withdraw", 12, tail=word(recipient))
    action("pay", 13, dst=recipient, tail=word(manager)+"cafe")
    action("pay", 3, dst=boundary)
    # Canonical addresses reach the token, including the zero address. Its
    # typed errors are observable on the child while the outer revert is empty.
    action("pay", 1, dst=0, error=tags["ERC20InvalidReceiver"]+word(0))
    for method, dst in (("withdraw", None), ("pay", recipient)):
        action(method, MAX, dst=dst, error=tags["ERC20InsufficientBalance"]+encode((client, 32, MAX)))
    action("fund", 20)
    action("pay", 52, dst=recipient)
    print("Treasury Cancun OK: manager and relay, short/dirty ABI, transferFrom, transfer, rollback")


if __name__ == "__main__":
    standalone(exercise, __doc__)
