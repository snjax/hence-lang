r"""Print an Exchange --history JSON using the repository's real ERC-20 runtime.

    mkdir -p .work
    python3 -B scripts/example_market_token.py > .work/MarketToken.json
    python3 -B scripts/fem.py build examples/historical .work/MarketToken \
        --engine market-slices --trust native --history .work/MarketToken.json
    python3 -B scripts/test_example_market_token.py

The token is already installed. Its balances and the future Exchange address's
ETH are initial state inputs, not claims about past liquidity provision. The
independent interpreter test checks actual outputs, nested calls and rollback.
Pass --certified-token to include the optional token initialization witness
for verifiers supporting certifiedTokens. This leaves the ledger and requests
unchanged. The receiving verifier checks the witness.
"""
import argparse
import json
import subprocess

from bundle import read_code
import lake_build
import market_history
import market_replay
from verify import ROOT


SENDER, NONCE, TOKEN, TREASURY = 100, 7, 400, 500
METHODS = ("setup(address)", "tokenAddress()", "getEthToTokenInputPrice(uint256)",
           "ethToTokenSwapInput(uint256,uint256)", "tokenToEthSwapInput(uint256,uint256,uint256)")


def history(*, certified_token=False, materialize=False) -> bytes:
    # Use the same CREATE, storage layout and selectors as the Lean model.
    lake_build.build("FormalEVM.EVM.CreateAddress", "FormalEVM.Token.Reads",
                     stdout=subprocess.DEVNULL)
    inputs = market_replay.check(f"""import FormalEVM.EVM.CreateAddress
import FormalEVM.Token.Reads
open FormalEVM
def pool := EVM.Create.address {SENDER} {NONCE}
#eval [pool.val, Token.balanceSlot pool.val, Token.balanceSlot {TREASURY}] ++
  {json.dumps(METHODS)}.map EVM.methodID
""")
    pool, reserve, treasury, *selectors = json.loads(inputs.stdout)
    setup, getter, quote, buy, sell = selectors
    requests = []

    def call(tag, *args, **options):
        data = tag.to_bytes(4, "big") + b"".join(n.to_bytes(32, "big") for n in args)
        requests.append(dict(sender=SENDER, data="0x" + data.hex(), gas=200000,
                             timestamp=len(requests) + 1, **options))

    call(setup, TOKEN)
    call(getter, readOnly=True)
    call(quote, 5, readOnly=True)
    call(buy, 11, 30, value=5, keep=False)  # Successful child transfer, discarded by parent.
    call(quote, 5, readOnly=True)
    call(buy, 11, 30, value=5)
    call(buy, 11, 30, value=5)  # Price moved below minTokens.
    call(sell, 5, 2, 30)  # No ERC-20 allowance. Roll back the preceding ETH payment.
    call(quote, 5, readOnly=True)

    allocation = 60
    accounts = [dict(address=SENDER, balance=1000), dict(address=pool, balance=20)]
    if not materialize:
        token = read_code(ROOT / "backend", "token.runtime.hex", 24576)
        accounts.append(dict(address=TOKEN, nonce=1, code="0x" + token.hex(),
                             storage=[[reserve, allocation], [treasury, 10**24 - allocation]]))
    data = dict(sender=SENDER, nonce=NONCE, gas=10000000, fuel=2048,
                accounts=accounts, requests=requests)
    if certified_token or materialize:
        data["certifiedTokens"] = [dict(address=TOKEN, creator=TREASURY,
                                        transfers=[dict(to=pool, amount=allocation)])]
        if materialize:
            data["certifiedTokens"][0]["materialize"] = True
    raw = json.dumps(data, indent=2).encode()
    market_history.render(raw)
    return raw


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--certified-token", action="store_true",
                      help="check the initial allocation against the supplied ERC-20 ledger")
    mode.add_argument("--materialize", action="store_true",
                      help="simulate the ERC-20 ledger from the initial allocation in Lean")
    print(history(**vars(parser.parse_args())).decode())
