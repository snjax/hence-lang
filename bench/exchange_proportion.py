"""Compare the shared V1 proportion block to five independent early exits."""
from collections import Counter
import random
import sys

from run import MAX, chain, check_gas_schedule, execute, intrinsic, toolchain, word

sys.path.insert(0, str(toolchain.ROOT / "backend"))
import proportion


def separate():
    """Same two products and quotients. Check and branch after each predicate."""
    image = proportion.Image()
    image.emit("42 @reply 128 LOAD 96 LOAD 64 LOAD 32 LOAD 0 LOAD")
    image.emit(f"""proportion: DEST {proportion.PRODUCTS} {proportion.QUOTIENTS}
        ISZERO @reject JUMPI @reject JUMPI DUP5 ISZERO @reject JUMPI
        DUP5 SWAP1 DIV SWAP1 SWAP3 XOR @reject JUMPI
        SWAP2 SWAP1 DIV XOR @reject JUMPI JUMP""")
    image.emit("reply: DEST 0 STORE 32 STORE 42 XOR @reject JUMPI 64 0 RETURN")
    image.emit("reject: DEST 0 0 REVERT")
    return image.link(), image.labels


def cases():
    for inc in (0, 1):
        yield from [(0, 0, 1, 1, inc), (1, 1, 0, 1, inc), (1, 2, 3, 0, inc),
                    (MAX, MAX, 1, 1, inc), (MAX, 0, 1, 2, inc), (0, 1, MAX, MAX, inc),
                    (10**18, 10**6, 12345, 1000, inc), (MAX, MAX, MAX, MAX, inc)]
        for n in (2, 997, 2**128, MAX):
            for delta in (-1, 0, 1):
                z = MAX//n + delta
                yield z, 1, n, MAX, inc
                yield 1, z, n, MAX, inc
    for value in (0, 1, MAX-1, MAX):
        yield 1, MAX, 1, 1, value
    rng = random.Random(798)
    for _ in range(64):
        yield tuple(rng.getrandbits(rng.randrange(1, 257)) for _ in range(5))


def reference(x, y, n, d, inc):
    if not n or not d or max(n*x, n*y) > MAX or n*x//d+inc > MAX:
        return False, "0x"
    return True, "0x"+(word(n*x//d+inc)+word(n*y//d)).hex()


def split_fee(x, y, n, d, inc):
    if not d:
        return 82
    if (n*x & MAX)//d+inc > MAX:
        return 95
    if not n:
        return 114
    if n*y > MAX:
        return 147
    return 174 if n*x > MAX else 182


def run(rpc):
    addr = "0x" + "00"*18 + "feed"
    sender = rpc.call("eth_accounts")[0]
    for name, generate in (("separate", separate), ("combined", proportion.sample)):
        code, labels = generate()
        rpc.call("anvil_setCode", addr, "0x"+code.hex())
        assert rpc.call("eth_getCode", addr, "latest") == "0x"+code.hex()
        hits = Counter()
        for args in cases():
            ref = reference(*args)
            good = ref[0]
            data = b"".join(map(word, args))
            tx = {"from": sender, "to": addr, "data": "0x"+data.hex(), "gas": hex(100000)}
            receipt = execute(rpc, tx, ref)
            # Input loads, sentinel and continuation address cost 35. On success,
            # validate the sentinel after two stores, expanding from zero to 64 bytes.
            overhead = 35 + (42 if good else 5)
            used = int(receipt["gasUsed"], 16) - intrinsic(data) - overhead
            expected = split_fee(*args) if name == "separate" else (139 if good else 131)
            assert used == expected, (args, used, expected)
            hits[good, used] += 1
        print(name, labels["reply"]-labels["proportion"], "bytes")
        for (ok, gas), count in sorted(hits.items()):
            print("  ", count, "successes" if ok else "reverts", "at", gas, "gas")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without Python -O")
    print("Anvil", toolchain.activate()["anvil"])
    with chain.anvil() as rpc:
        check_gas_schedule(rpc)
        run(rpc)
