"""Exercise SharePool with two independent deployments of the Fixed Token on Cancun.

    python3 -B scripts/test_share_pool_dsl_token.py .work/SharePool/package .work/Token/package
"""
import argparse
import json
from pathlib import Path

from allowance_fixture import chain
from test_fixed_token import check_abi
import test_pool_shares_evm as liquidity
import test_share_pool_evm as shares


def exercise(rpc, pool, token):
    check_abi(json.loads((token / "abi.json").read_bytes()))
    shares.check_abi(pool)
    # Each history starts with new contracts. The liquidity history checks
    # reserves, wallets and allowances after a failed second pull and swaps
    # rejected after a successful debit. The other redeems delegated shares.
    liquidity.exercise(rpc, pool, history_only=True, token_package=token)
    shares.exercise(rpc, pool, token_package=token)
    print("SharePool + two DSL Tokens on Cancun OK, deposits, withdrawals, both swaps and rollback")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pool", type=Path)
    parser.add_argument("token", type=Path)
    if not __debug__:
        parser.error("assertions must be enabled")
    args = parser.parse_args()
    with chain.anvil() as rpc:
        exercise(rpc, args.pool, args.token)
