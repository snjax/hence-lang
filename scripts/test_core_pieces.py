"""Code that several places share: refusals, repeated pieces, equal ends, and calls of shared functions.

    python3 -B scripts/test_core_pieces.py [--calls N]

Each of these options has to leave the meaning alone, so the code is played against the specification on Anvil. Each has to
shorten the code of a contract made for it, also at a high price of a byte. There the search for pieces once took some that
only looked cheaper: a caller that sees the whole statement leaves most of it out.
"""
import argparse
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from backend.core import chain, codegen, stock
from test_core_stock import check, export, unplaced

NONE = dict(failures=False, sparse=False, outline=False, aliases=False)
WAYS = {
    "plain": NONE,
    "failures": NONE | {"failures": True},
    "outline": NONE | {"outline": True},
    "default": {},
    "calls": {"void_returns": True, "order_calls": True, "adjoin": True},
    "short": {"void_returns": True, "order_calls": True, "adjoin": True, "byte_price": 14, "results": 6},
}


def made(spec, options):
    program, _ = stock.lower(spec, clock=64)
    out = codegen.compile(program, codegen.Options(packing=False, **options))
    assert not unplaced(out.hints), f"no place for {unplaced(out.hints)}"
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--calls", type=int, default=150)
    a = ap.parse_args()
    start = time.time()
    basket = export(ROOT / "tests/core/small/Basket.hence")
    assert isinstance(basket, dict), basket
    out = {k: made(basket, x) for k, x in WAYS.items()}
    size = {k: len(x.runtime) for k, x in out.items()}
    print("Basket:", ", ".join(f"{k} {n}" for k, n in size.items()), "bytes")
    for less, more in ("failures", "plain"), ("outline", "plain"), ("default", "outline"), ("calls", "default"), ("short", "calls"):
        assert size[less] < size[more], f"{less} takes {size[less]} bytes and {more} {size[more]}"
    shared = [f["name"] for f in out["outline"].hints["functions"] if f["name"].startswith("piece")]
    assert shared, "no piece of Basket is shared"
    with chain.anvil() as node:
        for k, x in out.items():
            stats = check(node, k, basket, x, a.calls, 1)
            assert stats and stats["ok"] >= a.calls//10, f"{k}: {stats}"
            print(k, stats)
    print(f"{time.time()-start:.0f} s")


if __name__ == "__main__":
    main()
