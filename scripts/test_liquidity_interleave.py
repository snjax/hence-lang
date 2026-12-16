"""Run the original linked Cancun checks plus direct Token transactions between market operations.

    python3 -B scripts/test_liquidity_interleave.py .work/LiquidityMarket .work/Token

Use --write-scope DIR to export the expanded LiquidityInterleave.scope.json.
"""
from functools import partial

from test_liquidity_market_evm import exercise
from token_scope_fixture import run


if __name__ == "__main__":
    run(partial(exercise, interleave=True), __doc__, client="LiquidityMarket",
        provider="LiquidityInterleave", local_pairs=False, direct_pulls=True)
