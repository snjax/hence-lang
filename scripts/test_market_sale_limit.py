"""Compile independent lower and upper price bounds through the full Market link."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

import market_fee
import verify_market as package
from test_hence_market import hence
from test_market_floor import FLAGS, SOURCE, original
from test_market_trade import live_market, market

NAME = "ExchangeActions.hence"
BASE = package.read(SOURCE, package.SOURCES)
BOUNDS = ((b"eth >= minEth", b"eth > minEth"), (b"sold <= maxTokens", b"sold < maxTokens"))


def edit(mask):
    source = BASE[NAME]
    for index, (a, b) in enumerate(BOUNDS):
        if mask & (1 << index):
            assert b"require " + a + b"\n" in source
            source = source.replace(b"require " + a + b"\n", b"require " + b + b"\n", 1)
    return source


def exercise():
    plans = market.trade_plans([edit(i).decode() for i in range(4)])
    reference = original("runtime.hex")
    outputs = []
    for i, plan in enumerate(plans):
        code, labels, _ = market.link_runtime(plan, fixed_seed=True)
        if not i:
            assert code == reference
        assert len(code) == len(reference) + i.bit_count(), (i, len(code))
        for path, pc, loose, tight in (("tokenInput", "tiPrice", "11", "1015"),
                                        ("tokenOutput", "toPrice", "10", "1115")):
            strict = bool(i & (1 if path == "tokenInput" else 2))
            assert [x["strict"] for x in plan["direct"] if x["path"] == path] == [strict] * 2
            assert code[labels[pc]:].startswith(bytes.fromhex("5b80602435" + (tight if strict else loose) + "603f57"))
        outputs.append(code)
    return outputs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    images = exercise()
