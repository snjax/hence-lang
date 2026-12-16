"""Read user balances, reject overdrafts before CALL and withdraw through the actual ERC-20."""
from functools import partial

from allowance_fixture import standalone
from test_mint_after_call_evm import exercise


if __name__ == "__main__":
    standalone(partial(exercise, vault=True), __doc__)
