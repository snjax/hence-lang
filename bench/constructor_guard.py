"""Check fixed-ABI builders on Cancun, including the exact price of every refusal."""
import argparse
import sys

from run import MAX, chain, check_gas_schedule, toolchain, word

sys.path.insert(0, str(toolchain.ROOT))
from backend import constructor


def expected(data, suffix, rt, types, bindings, required, deadline, now, sender, value, distinct=()):
    """Compute storage and gas from the input plan, independently of the emitter."""
    def push_price(n):
        return 3 if n else 2

    fee = 53000 + 2*((len(data)+31)//32) + sum(16 if x else 4 for x in data)
    fee += 29
    if value or len(suffix) != len(types)*32:
        return None, fee + 5
    args = [int.from_bytes(suffix[i:i+32], "big") for i in range(0, len(suffix), 32)]
    words = (len(rt)+len(suffix)+31)//32
    fee += 12 + 6*words + words**2//512
    for ty, n in zip(types, args, strict=True):
        if ty == "address":
            fee += 25
            if n >= 2**160:
                return None, fee + 5
    for i in required:
        fee += 22
        if not args[i]:
            return None, fee + 5
    for i, j in distinct:
        fee += 28
        if args[i] == args[j]:
            return None, fee + 5
    slots = {}
    if deadline:
        slot, delay = deadline
        fee += 30 + push_price(delay)
        if now + delay > MAX:
            return None, fee + 5
        slots[slot] = now + delay
    for slot, kind, n in bindings:
        if kind == "arg":
            slots[slot] = args[n]
            fee += 6
        elif kind == "sender":
            slots[slot] = sender
            fee += 2
        else:
            slots[slot] = n
            fee += push_price(n)
    fee += sum(push_price(k) + (22100 if v else 2200) for k, v in slots.items())
    return slots, fee + 5 + 200*len(rt)


def deploy(rpc, init, rt, types, bindings, required, deadline, args,
           *, distinct=(), value=0, short=False, now=None):
    sender = rpc.call("eth_accounts")[1]
    if now is None:
        now = int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16) + 10
    rpc.call("evm_setNextBlockTimestamp", now)
    data = init + args
    slots, gas = expected(data, args, rt, types, bindings, required, deadline,
                          now, int(sender, 16), value, distinct)
    tx = {"from": sender, "data": "0x"+data.hex(), "gas": hex(gas-short), "value": hex(value)}
    receipt = rpc.send(tx)
    stamp = rpc.call("eth_getBlockByNumber", receipt["blockNumber"], False)["timestamp"]
    assert int(stamp, 16) == now
    ok = slots is not None and not short
    assert int(receipt["status"], 16) == ok and not receipt["logs"], receipt
    assert int(receipt["gasUsed"], 16) == gas-short, (gas-short, receipt)
    addr = receipt["contractAddress"]
    if ok:
        assert rpc.call("eth_getCode", addr, "latest") == "0x"+rt.hex()
        for k, v in slots.items():
            assert int(rpc.call("eth_getStorageAt", addr, hex(k), "latest"), 16) == v
    elif addr:
        assert rpc.call("eth_getCode", addr, "latest") == "0x"
    return addr, gas


def invalid_plans():
    # Two checks put this image right at the EIP-3860 limit with the ABI suffix.
    many = ["uint"] * 1533
    pairs = [(0, 1532), (1, 2)]
    assert len(constructor.creation(bytes(43), many, [], distinct=pairs)) + 32*len(many) == 49152
    try:
        constructor.creation(bytes(44), many, [], distinct=pairs)
    except ValueError:
        pass
    else:
        raise AssertionError("oversized constructor accepted")
    for types, fields, opts in (
            (["int"], [], {}),
            ([], [(0, "arg", 0)], {}),
            ([], [(0, "addr", 2**160)], {}),
            ([], [(0, "unknown", 0)], {}),
            (["uint"], [], {"nonzero": (1,)}),
            (["uint"], [], {"nonzero": (-1,)}),
            ([], [(7, "sender", 0)], {"deadline": (7, 1)}),
            ([], [], {"deadline": (0, MAX+1)})):
        try:
            constructor.creation(b"", types, fields, **opts)
        except ValueError:
            continue
        raise AssertionError((types, fields, opts))


def check(rpc):
    # Non-aligned runtime, sparse slots, the last address unused, one input reused.
    rt = b"\x00"*257
    types = ["address", "uint", "address", "address"]
    fields = [(0, "arg", 1), (1, "arg", 0), (8, "arg", 1), (12, "arg", 2),
              (2**80, "sender", 0), (5, "lit", MAX), (3, "addr", 0)]
    good = word(0) + word(MAX) + word(2**160-1) + word(0)
    count = 0

    def run(args=good, *, required=(), distinct=(), deadline=None, **kw):
        nonlocal count
        init = constructor.creation(rt, types, fields, nonzero=required, distinct=distinct,
                                    deadline=deadline)
        count += 1
        return deploy(rpc, init, rt, types, fields, required, deadline, args, distinct=distinct, **kw)

    run(bytes(len(good)))
    run(required=(1, 2))
    run(deadline=(9, 0))
    run(deadline=(9, 60*86400))
    opts = dict(required=(2, 1), deadline=(MAX, 60*86400))
    run(**opts)
    run(short=True, **opts)
    run(value=1, **opts)
    for args in (good[:-1], good+b"\x00", good[:32]+word(0)+good[64:],
                 good[:64]+word(0)+good[96:], good[:96]+word(2**160),
                 bytes(96)+word(MAX)):
        run(args, **opts)
    for delta in (0, 1):
        now = int(rpc.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16) + 10
        run(deadline=(9, MAX-now+delta), now=now)
    # Equal inputs 0 and 3 are allowed. Only the two named pairs are guarded.
    pairs = ((0, 2), (2, 3))
    run(distinct=pairs, **opts)
    run(distinct=pairs, short=True, **opts)
    run(good[64:96]+good[32:], distinct=pairs, **opts)   # first pair
    run(good[:96]+good[64:96], distinct=pairs, **opts)  # second pair
    run(bytes(len(good)), distinct=pairs, **opts)        # earlier nonzero failure
    run(bytes(len(good)), distinct=pairs)                # equal zero operands
    print(f"Checked {count} constructor receipts including exact gas, deadlines and argument guards")


def check_pool(rpc):
    from backend import three_pool
    rt = three_pool.runtime()[0]
    init = three_pool.creation(rt)
    # The deployed value of A initializes both sides of the ramp.
    fields = [(slot, "arg", i) for i, slots in enumerate(
        ((8,), (0,), (1,), (2,), (9,), (10, 11), (6,), (7,))) for slot in slots]
    guard = (1, 2, 3)
    deadline = (20, 5184000)
    types = ["address"]*5 + ["uint"]*3
    args = [0, 10, 20, 2**160-1, 0, MAX, 0, MAX]
    suffix = b"".join(map(word, args))

    def case(data, **kw):
        return deploy(rpc, init, rt, types, fields, guard, deadline, data, **kw)

    addr, gas = case(suffix)
    for k in (3, 4, 5, *range(12, 20)):
        assert int(rpc.call("eth_getStorageAt", addr, hex(k), "latest"), 16) == 0
    case(suffix, short=True)
    case(suffix, value=1)
    case(suffix[:-1])
    case(suffix+b"x")
    for bad, positions in [(0, guard), (2**160, range(5))]:
        for pos in positions:
            case(suffix[:32*pos]+word(bad)+suffix[32*(pos+1):])
    print(f"ThreePool checked 13 receipts, 21 slots, {gas} gas at the boundary values")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pool", action="store_true", help="include the ThreePool constructor")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    invalid_plans()
    toolchain.activate()
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        check(rpc)
        if args.pool:
            check_pool(rpc)
