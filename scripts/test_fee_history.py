"""Replay both pools at 998/1000 on a private Cancun Anvil.

    PATH="$PWD/.work/bench:$PATH" python3 -B scripts/test_fee_history.py PACKAGE [--verify]

PACKAGE is the market-slices build of Exchange.hence with 997 replaced by 998.
--verify also runs the native Lean certificate check on the new receipts.
"""
import argparse
import json
from pathlib import Path
from shutil import copytree
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase

import market_replay
import service_receipts
import verify_market as market
from test_hence_market import hence

sys.path.insert(0, str(market.ROOT / "bench"))
import v1_market_history as history

FEE = (998, 1000)


def exercise(package: Path, *, verify=False, fee=FEE, engine="market-slices"):
    if not __debug__:
        raise ValueError("requires assertions")
    package = package.resolve()
    source = market.read(market.ROOT / "examples/historical", market.SOURCES)
    source["Exchange.hence"] = (source["Exchange.hence"].replace(b"997", str(fee[0]).encode())
                                .replace(b"1000", str(fee[1]).encode()))
    assert market.read(package, market.SOURCES) == source
    files = market.read(package, market.IMAGES)
    base, total = market_replay.pricing(*market.images(files))

    # The oracle recomputes limits, logs, token and LP balances after every
    # operation, including both hops of token-to-token and exchange routes.
    records, rows, gas = history.replay(False, package=package, fee=fee)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        trace = work / "receipts"
        market.write({k: v.encode() for k, v in records.items()}, trace)
        batch = service_receipts.batch(files, trace, base=base, total=total)
        summary = batch.summary
        assert len(rows) == summary["transactions"] == 173 and summary["nested"] == 190
        assert sum(gas) == summary["gasUsed"]
        assert "comparison" not in summary
        prior = json.loads((history.OUT / "inputs.json").read_bytes())
        pool = summary["addresses"]["poolA"]
        assert prior["closingBalances"][pool] != rows[-1]["balances"][pool]
        print(f"{fee[0]}/{fee[1]} on Cancun: {len(rows)} receipts, {summary['nested']} child calls, "
              f"{sum(gas)} gas", flush=True)

        # A new price must not be attested by receipts for the old images.
        with TestCase().assertRaisesRegex(ValueError, "history image differs from supplied bytecode"):
            service_receipts.batch(files, history.OUT, base=base, total=total)
        # The V1 run uses different calldata once a price-derived limit changes.
        # Its gas must not be compared to this run as if the inputs were equal.
        copytree(history.OUT / "v1", trace / "v1")
        with TestCase().assertRaisesRegex(ValueError, "unaligned transactions at 99"):
            service_receipts.batch(files, trace, base=base, total=total, compare=True)

        if verify:
            market.write(source, work / "source")
            from test_market_requests import EXAMPLE, example
            extra = ["--requests", EXAMPLE] if engine == "market" else []
            output = hence(work, "verify", work / "source", package, "--engine", engine,
                         "--trust", "native", "--replay", trace, *extra)
            result = json.loads(output.splitlines()[-1])
            assert result["swapFee"] == dict(net=fee[0], scale=fee[1])
            assert result["trust"]["policy"] == "native"
            if engine == "market":
                example(result)
                assert result["scope"] == "Market.ModelDelivery"
                for name in ("transactions", "nested", "gasUsed", "addresses", "tokenModel"):
                    assert result["replay"][name] == summary[name]
                assert result["replay"]["serviceModel"] == "DSL.Exchange.Full.program"
                assert result["replay"]["certificateSHA256"] == result["trust"]["sourceProofSHA256"]
            else:
                assert result["replay"] == dict(summary, certificateSHA256=result["trust"]["sourceProofSHA256"])
            print(f"Native {engine} receipt certificate checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--verify", action="store_true")
    options = parser.parse_args()
    exercise(options.package, verify=options.verify)
