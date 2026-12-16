"""Exercise SharePool with two independent deployments of the Fixed Token on Cancun.

    python3 -B scripts/test_share_pool_dsl_token.py .work/SharePool/package .work/Token/package

Use --write-scope examples/fixed to refresh the two PairScope request files
or --check-scope examples/fixed to compare them with the observed calls.
"""
import json

from token_scope_fixture import run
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
    run(exercise, __doc__, client="SharePool", provider="Token", local_pairs=True)
