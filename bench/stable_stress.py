"""Compare the hint-driven and binary-search code paths on the same reachable states."""
import random
import sys
from importlib.util import module_from_spec, spec_from_file_location

from stable import BACKEND, PAIRS, UNIT, SCALE, SUPPLY, POOL, A, Profile, chain, isolated, quote, toolchain


def image(hints):
    sys.path.insert(0, str(BACKEND))
    try:
        spec = spec_from_file_location("stable_backend", BACKEND / "stable.py")
        backend = module_from_spec(spec)
        spec.loader.exec_module(backend)
    finally:
        sys.path.pop(0)
    files = backend.artifacts(hints)
    return [bytes.fromhex(files[f"stable.{x}.hex"].strip()[2:]) for x in ("creation", "runtime")]


def stress(pool, init, code):
    with isolated(pool.rpc):
        pool.suite(init, code)
    pool.rpc.call("anvil_setCode", POOL, "0x" + code.hex())
    pool.tokens(POOL, UNIT)
    lots = 10**8
    pool.seed(lots)
    r, fees = dict.fromkeys(UNIT, lots*SCALE), dict.fromkeys(UNIT, 0)
    rng, count = random.Random(0x27D4), 0
    for _ in range(100):
        name = rng.choice(tuple(PAIRS))
        i, j, _ = PAIRS[name]
        maximum = SUPPLY - r[i] // UNIT[i] - fees[i]
        value = rng.randint(1, min(maximum, 10**rng.randint(4 if i != A else 14, 24)))
        paid, _ = quote(name, r, value)
        if paid == 0:
            pool.fail(name, value, 1)
        else:
            count += 1
            pool.swap(name, value, r, fees)
        pool.state(r, fees, 3*lots*SCALE)
    return count, r, fees


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    toolchain.activate()
    with chain.anvil() as rpc:
        pool = Profile(rpc)
        with isolated(rpc):
            actual = stress(pool, *image(True))
        assert stress(pool, *image(False)) == actual and actual[0] > 0
        print(f"{actual[0]}/100 swaps settled, both code paths agree with the integer model")
