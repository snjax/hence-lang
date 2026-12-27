"""Refusals share their code, and the one without a reason stands near the start.

    python3 -B scripts/test_core_refusals.py [--calls N]

Reasons of the same length differ only in their text, so the rest of their code stands once. This must not change what a
refused call returns. The code is played against the specification on Anvil, which compares the data of every refusal.
"""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from backend.core import chain, codegen, stock
from backend.core.evm import disassemble
from test_core_stock import check, export, unplaced

REASONS = ["The jar has no room for it", "The jar is short of coins", "Only the keeper closes it",
           "This one needs more than a single word, since it is longer than thirty-two bytes"]
SOURCE = """contract Jar {
  state coins, room: UInt
  state keeper: address
  state closed: bool
  error Late(UInt, address)
  invariant coins <= room
  constructor(limit: UInt) {
    room = limit
    keeper = caller
  }
  external put(a: UInt) {
    require !closed
    require coins + a <= room else "%s"
    coins += a
  }
  external take(a: UInt) {
    require !closed
    require a <= coins else "%s"
    require a <= 10^9 else "%s"
    coins -= a
  }
  external widen(a: UInt) {
    require caller == keeper else "%s"
    require a >= coins else "%s"
    room = a
  }
  external close(before: UInt) {
    require caller == keeper else "%s"
    require now < before else Late(before, caller)
    closed = true
  }
  external view share(a: UInt, b: UInt) {
    require a <= b && b <= 10^30 && 0 < b
    return a * coins / b
  }
  external view left() { return room - coins }
  // The dispatcher falls into one of these two. Each is so long that a refusal behind it is out of reach of a short jump.
  external view first(a: UInt[4], b: UInt[4]) { %s }
  external view second(a: UInt[4], b: UInt[4]) { %s }
}
"""
LONG = "require %s\n    return (%s)" % (" && ".join(f"a[{i}] < 10^{20+i} && b[{i}] < a[{i}]" for i in range(4)),
                                         ", ".join(f"(a[{i}] - b[{i}]) * {j} + coins" for i in range(4) for j in (3, 5)))
SOURCE %= (REASONS[0], REASONS[1], REASONS[3], REASONS[2], REASONS[0], REASONS[2], LONG, LONG.replace("coins", "room"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--calls", type=int, default=300)
    a = ap.parse_args()
    start = time.time()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"Jar.hence"
        path.write_text(SOURCE)
        spec = export(path)
    assert isinstance(spec, dict), spec

    def made(failures):
        out = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False, failures=failures))
        assert not unplaced(out.hints), f"no place for {unplaced(out.hints)}"
        return out
    each, shared = made(False), made(True)
    ops = lambda out: [(pc, op) for pc, op, _ in disassemble(out.runtime)]
    count = lambda out: sum(op == "revert" for _, op in ops(out))
    print(f"{len(each.runtime)} bytes with {count(each)} reverts, shared {len(shared.runtime)} with {count(shared)}")
    assert len(shared.runtime) < len(each.runtime) and count(shared) < count(each)
    for r in REASONS:
        # The code of a word may leave out the zero bits at its end.
        whole = r[:32].encode().ljust(32, b"\0")
        short = int.from_bytes(whole, "big")
        while short % 2 == 0:
            short //= 2
        stands = sum(shared.runtime.count(x) for x in {whole, short.to_bytes((short.bit_length()+7)//8, "big")})
        assert stands == 1, f"the reason {r!r} stands {stands} times"
    trap = shared.runtime.index(b"\x5b\x5f\x5f\xfd")
    assert trap < 256 <= each.runtime.index(b"\x5b\x5f\x5f\xfd"), f"the refusal without a reason stands at {trap}"
    with chain.anvil() as node:
        for name, out in ("each", each), ("shared", shared):
            stats = check(node, name, spec, out, a.calls, 1)
            assert stats and min(stats["ok"], stats["reverted"]) >= a.calls//10, f"{name}: {stats}"
            print(name, stats)
    print(f"{time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
