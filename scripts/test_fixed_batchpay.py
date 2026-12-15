"""Exercise a Fixed BatchPay package with the real ERC-20 on Cancun.

    python3 scripts/test_fixed_batchpay.py .work/BatchPay
"""
from allowance_fixture import encode, standalone
from fixed_token_fixture import TRUE, TokenFixture, check_call
from run import MAX, execute
from scenario import word


def exercise(rpc, package):
    f = TokenFixture(rpc, package, {
        "stored()": ("view", ["uint256"]),
        "split(address,address,uint256,uint256)": ("nonpayable", []),
    })
    tags, token = f.tags, f.token
    payer, other, left, right = rpc.call("eth_accounts")[1:5]
    client = f.install(f.deployer, token)
    balances = {a: 0 for a in (client, payer, other, left, right)}
    allowed = {payer: 0, other: 0}
    last = 0

    def state():
        rpc.check([
            ("eth_getStorageAt", [client, "0x0", "latest"], "0x"+word(token)),
            ("eth_getStorageAt", [client, "0x1", "latest"], "0x"+word(last)),
            ("eth_call", [{"to": client, "data": tags["stored"]}, "latest"], "0x"+word(last)),
            *(("eth_call", [{"to": token, "data": tags["balanceOf"]+word(a)}, "latest"], "0x"+word(n))
              for a, n in balances.items()),
            *(("eth_call", [{"to": token, "data": tags["allowance"]+encode((a, client))}, "latest"], "0x"+word(n))
              for a, n in allowed.items()),
        ], "BatchPay state and ERC-20 balances and allowances")

    def approve(owner, n):
        f.approve(owner, client, n)
        allowed[owner] = n
        state()

    def split(first, second, a, b, *, sender=payer, tail="", denied=0, error=None):
        nonlocal last
        assert denied in (0, 1, 2) and bool(denied) == bool(error)
        transfers = [(first, a), (second, b)]
        data = tags["split"]+encode((first, second, a, b))+tail
        logs = [] if denied else [f.event("Transfer", sender, dst, n) for dst, n in transfers]
        tx = {**f.base, "from": sender, "to": client, "data": data}
        trace = rpc.call("debug_traceCall", tx, "latest", {"disableStorage": True, "disableMemory": True})
        assert trace["failed"] == bool(denied)
        calls = f.send(sender, client, data, ok=not denied, logs=logs)
        assert len(calls) == (denied or 2)
        for i, (frame, (dst, n)) in enumerate(zip(calls, transfers), 1):
            request = tags["transferFrom"]+encode((sender, dst, n))
            assert not check_call(frame, "CALL", client, token, request, error if i == denied else TRUE, i != denied)

        # One lock covers both transfers. A failed child exits without publishing last.
        ops = [x for x in trace["structLogs"] if x["depth"] == 1 and x["op"] in
               ("TLOAD", "TSTORE", "CALL", "SSTORE")]
        assert [x["op"] for x in ops] == ["TLOAD", "TSTORE"] + ["CALL"]*len(calls) + (
            [] if denied else ["SSTORE", "TSTORE"])
        key = ops[0]["stack"][-1]
        assert ops[1]["stack"][-1] == key and int(ops[1]["stack"][-2], 16) == 1
        if not denied:
            assert ops[-1]["stack"][-1] == key and int(ops[-1]["stack"][-2], 16) == 0
            for dst, n in transfers:
                balances[sender] -= n
                balances[dst] += n
                if allowed[sender] != MAX:
                    allowed[sender] -= n
            last = b
        state()

    state()
    for owner, n in [(payer, 100), (other, 17)]:
        f.fund(owner, n)
        balances[owner] = n
    allowance = tags["ERC20InsufficientAllowance"]
    split(left, right, 1, 2, denied=1, error=allowance+encode((client, 0, 1)))
    approve(payer, 75)
    approve(other, 17)

    data = tags["split"]+encode((left, right, 1, 2))
    for size in range(132):
        assert not f.send(payer, client, data[:2+size*2], ok=False)
    for bits in (1 << 160, 1 << 255, MAX ^ ((1 << 160)-1)):
        for a, b in ((bits | int(left, 16), right), (left, bits | int(right, 16))):
            assert not f.send(payer, client, tags["split"]+encode((a, b, 1, 2)), ok=False)
    execute(rpc, {**f.base, "from": payer, "to": client, "data": data, "value": "0x1"}, (False, "0x"))
    assert not f.send(payer, client, "0xffffffff", ok=False)
    state()

    split(left, right, 13, 7, tail=word(other)+"cafe")
    # The second call sees only 35 left. The outer revert must restore all 55.
    split(left, right, 20, 36, denied=2, error=allowance+encode((client, 35, 36)))
    split(left, right, 56, 1, denied=1, error=allowance+encode((client, 55, 56)))
    split(left, 0, 5, 9, denied=2, error=tags["ERC20InvalidReceiver"]+word(0))
    split(left, left, 8, 9)
    split(payer, client, 31, 7)  # Self-transfer consumes allowance once.
    split(left, other, 12, 5, sender=other)
    approve(payer, 100)
    split(left, right, 12, 45, denied=2, error=tags["ERC20InsufficientBalance"]+encode((payer, 44, 45)))
    approve(payer, MAX)
    split(right, payer, 0, 56)
    split(right, client, 56, 0)
    print("BatchPay Cancun OK: two ordered transfers, one lock, rollback, aliases, strict ABI")


if __name__ == "__main__":
    standalone(exercise, __doc__)
