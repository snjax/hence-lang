"""Compare both storage layouts at the encoding boundary on a live ThreePool."""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(root / "bench"), str(root / "untrusted")]
import core_gas as gas
import core_pools as pools
import run


def ramps(t, code):
    pool, units, _ = pools.opened(t, code)
    t.act("deposit", pool, pools.ADD, [10**6 * u for u in units], 0)
    tag = 2**65 - 1
    for i, end in enumerate((tag-1, tag, tag+1, 2**256-1, tag-1)):
        t.act(f"set {i}", pool, "ramp_A(uint256,uint256)", 2500, end, seconds=90000)
        assert int(t.act(f"until {i}", pool, "future_A_time()"), 16) == end
        t.act(f"A {i}", pool, "A()")
        t.act(f"get {i}", pool, pools.GET, 0, 1, 1000 * units[0])
        t.act(f"stop {i}", pool, "stop_ramp_A()")
        stop = t.time
        assert int(t.act(f"time {i}", pool, "future_A_time()"), 16) == stop


def main():
    run.toolchain.activate()
    source = "examples/core/ThreePool.hence"
    options = "tree:.,packing=true,clock=64"
    separate, _ = gas.image(options + ",deadlines=false", source)
    packed, _ = gas.image(options, source)
    assert separate != packed
    with run.chain.anvil() as rpc:
        observed, prices = pools.compare(rpc, "pool", packed, None, None, history=ramps,
                                         images=[(separate, ["separate"])])
    print(len(observed.rows), "equal observations")
    print("call       separate   packed    change")
    for key, after in observed.gas.items():
        before = prices[0][1][key]
        print(f"{key:10} {before:8} {after:8} {after-before:+9}")


if __name__ == "__main__":
    main()
