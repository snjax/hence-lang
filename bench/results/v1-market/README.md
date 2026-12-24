# Two live V1 exchanges from CREATE

The [Market image](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/market.py) and the [historical V1 Exchange](../../../experiment/uniswap/README.md) completed the same funded history on Anvil 1.4.4, Cancun. Each had a successful call to **all 34 named methods** and to the empty payable fallback. All six exchange event types occurred. The history checks observable results on these inputs. It does not establish equivalence on arbitrary inputs or against arbitrary external contracts.

## Reproduce

Use the [pinned tools](../../README.md) from the repository root.

```sh
python3 bench/toolchain.py
python3 -B bench/v1_market.py --check
```

The [runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1_market.py) checks the SHA-256 hashes of the original creation bytes, ABI and Vyper source from [Uniswap/v1-contracts c10c08d](https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da). It links the candidate again, checks available hex files and compares all five generated data files byte for byte. Use `--write` to refresh the measurements after changing an implementation. The [record](record.json) contains exact image digests, addresses, event topics, method selectors, hashes of observed calls and a decoded trace of the empty payable fallback.

Each trial starts at nonce zero from the same fresh snapshot. Five transactions deploy two [ERC-20 tokens](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.runtime.hex), two exchanges and an immutable [two-entry registry](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/registry.py). The registry forwards setup to the matching exchange and implements `getExchange(address)`. This fixture omits the historical factory's creation and administration features. The runner verifies creation results, deployed code and initial mint logs. It uses no code, storage or balance overrides. Ordinary token transfers and approvals fund the second user. Real liquidity deposits establish the reserves.

## Results

| Per exchange | Market | Historical V1 |
|---|---:|---:|
| Creation bytes | 3,209 | 12,468 |
| Runtime bytes | 3,190 | 12,440 |
| Deployment gas | 742,708 | 2,734,471 |

The [receipt table](gas.tsv) includes all five deployments and six ERC-20 funding transactions. The following totals exclude those rows and the four [decoder differences](differences.tsv). Every other receipt is counted once, including nested operations. Gas includes intrinsic cost and reflects refunds. Setup through the registry includes the forwarder's cost. Delta is Market minus historical V1. The amount of gas saved depends on the chosen history.

| Phase | Calls | Reverts | Market | Historical V1 | Delta |
|---|---:|---:|---:|---:|---:|
| Setup and getters | 22 | 4 | 606,920 | 761,124 | −154,204 |
| Four price methods | 20 | 12 | 546,920 | 575,090 | −28,170 |
| Add and remove liquidity | 18 | 11 | 874,581 | 884,564 | −9,983 |
| LP ledger | 28 | 4 | 890,830 | 922,818 | −31,988 |
| Direct swaps and receive | 38 | 27 | 1,230,295 | 1,277,129 | −46,834 |
| Two-exchange swaps | 33 | 25 | 1,624,406 | 1,742,114 | −117,708 |
| Invalid address and value | 2 | 2 | 43,449 | 44,260 | −811 |
| **Total** | **161** | **85** | **5,817,401** | **6,207,099** | **−389,698** |

The [per-method table](methods.tsv) shows each success and revert range separately. Market used less gas on 76 of 76 successes and 83 of 85 reverts. Both losses were `addLiquidity` reverts after the first deposit. With zero ETH, gas was 24,004 against 21,846. With zero maximum tokens, gas was 23,920 against 21,762. The candidate reads the LP supply before checking those arguments. Moving the deadline check earlier lets an expired deposit revert before that read.

## What is compared

The runner models both ERC-20s and both LP ledgers, and computes the [integer prices](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/exchange_price.py) from the live reserves. It compares status, raw output or error, ordered emitters, topics and data, and the sequence of nested calls with callers, targets, values, calldata and replies. Every receipt is followed by checks of ETH balances including transaction fees, token and LP supplies, tracked balances, allowances, setup fields, registry results, getters and their corresponding physical storage slots. The model checks supply conservation on this finite set of accounts. The result column contains returned words in decimal, `ok` for empty success and `revert` for empty failure.

Trades cover exact inputs and outputs, direct recipients, refunds, slippage limits, deadlines and cross-exchange calls by address and registry lookup. One failed swap sends ETH before a token rejects the debit with an allowance error. Another executes the first token debit before the peer rejects the minimum output. Both receipts roll back the transfers and logs. The history includes partial removal, a full drain of the second pool and a fresh deposit. Sending 10¹⁵ wei with empty calldata yielded an empty response and the ordered logs `Transfer`, `TokenPurchase` in both trials.

## Decoder differences

The four additional mined cases have different outcomes. Historical V1 accepts one byte, three bytes or the unknown selector `0xffffffff` with ETH as a purchase. Market allows only empty calldata through this path. Historical `balanceOf` with no argument reads the zero address, while Market rejects the truncated input. Each purchase probe runs in a separate snapshot.

There are also 133 [unmined ABI probes](abi.tsv). Each starts from a successful invocation, or the direct pool entry for setup. They cover trailing bytes, removal of the last calldata byte, nonpayable calls with value, and a high bit in each address parameter. All 12 views are also invoked through a real STATICCALL in a simulated constructor. In 20 truncated cases V1 completes and Market rejects. A successful V1 truncation can change the decoded argument. For the remaining probes, the runner verifies matching response bytes and status. These probes do not contribute gas to the tables.
