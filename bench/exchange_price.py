"""Check the two isolated V1 price continuations with a 64-byte scratch memory."""
import random
import sys

from run import MAX, chain, check_gas_schedule, execute, intrinsic, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "backend"))
import price


def cases():
    # Include both sides of each checked product, sum and subtraction.
    yield from [(0, 1, 1), (1, 0, 1), (1, 1, 1), (1, 2, 1), (1, 1, 2),
                (0, 0, MAX), (MAX, MAX, MAX), (MAX, 2, 1), (1, 1, MAX),
                (10**18, 10**6, 12345), (10**17, 2**170, 1),
                (997, 1001, 1), (997, 2, 1), (997, 2, 997)]
    for d in (-1, 0, 1):
        yield 1, MAX//997 + d, 1
        yield 1, 1 + MAX//997 + d, 1
        yield 1, 1, MAX//997 + d
        yield (MAX-997)//1000 + d, 1, 1
        yield MAX//1000 + d, 2, 1
        yield 1, MAX, MAX//1000 + d
    rng = random.Random(997)
    for _ in range(48):
        x = rng.getrandbits(rng.randrange(1, 257))
        y = rng.getrandbits(rng.randrange(1, 257))
        n = max(1, rng.getrandbits(rng.randrange(1, 257)))
        yield x, y, n


def quote(output, x, y, n, *, net=997, scale=1000):
    assert n > 0
    if output:
        a, b = x*n*scale, (y-n)*net
        if x > 0 and n < y and a <= MAX and b <= MAX:
            return a//b+1
    else:
        a, b = n*net*y, x*scale+n*net
        if x > 0 and y > 0 and a <= MAX and b <= MAX:
            return a//b
    return None


def run(rpc):
    code, _ = price.sample()
    addr = "0x" + "00"*18 + "feed"
    sender = rpc.call("eth_accounts")[0]
    rpc.call("anvil_setCode", addr, "0x"+code.hex())
    assert rpc.call("eth_getCode", addr, "latest") == "0x"+code.hex()
    for output in (False, True):
        hits = {True: 0, False: 0}
        for x, y, n in cases():
            result = quote(output, x, y, n)
            good = result is not None
            data = word(x)+word(y)+word(n)+(b"\x01" if output else b"")
            tx = {"from": sender, "to": addr, "data": "0x"+data.hex(), "gas": hex(100000)}
            receipt = execute(rpc, tx, (good, "0x"+word(result).hex() if good else "0x"))
            # Exclude the harness, both continuations and transaction intrinsic gas.
            overhead = (64 if output else 53) + (11 if good else 5)
            used = int(receipt["gasUsed"], 16) - intrinsic(data) - overhead
            expected = (123 if output else 117) if good else 101
            assert used == expected, (tx, used, expected)
            hits[good] += 1
        assert all(hits.values())
        print("output" if output else "input",
              hits[True], "successes at", 123 if output else 117, "gas,",
              hits[False], "reverts at 101 gas")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without Python -O")
    print("Anvil", toolchain.activate()["anvil"])
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        run(rpc)
