# Exchange against historical Uniswap V1

The [16-method image](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/exchange.py) implements setup, the factory and token getters, the nine LP methods, and all four price queries. The [historical Exchange](../../../experiment/uniswap/README.md) also has liquidity management, swaps and a payable fallback. This comparison covers **16 of 34 named methods**. It measures execution on Cancun Anvil and provides no equivalence claim for the entire exchange.

## Reproduce

Use the [pinned tools](../../README.md). From the repository root, run

```sh
python3 -B backend/exchange.py --check
python3 -B bench/v1_exchange.py --check
```

The [runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1_exchange.py) checks the SHA-256 digests of the Vyper source, ABI and published creation code from [Uniswap/v1-contracts c10c08d](https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da). It matches all 16 signatures, selectors, mutability, return types and both event topics and indexing against the [current ABI export](../history/abi-current.tsv). The [record](record.json) includes byte lengths, digests, addresses, deployment gas and separate decoder probes. The check reruns every transaction and compares the generated files byte for byte. Use `--write` to refresh them after an intentional change.

## Scope and gas

Anvil 1.4.4 starts from a fresh Cancun chain. The first account deploys the project's [ERC-20](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.runtime.hex) with nonce 0. Each trial starts from the same post-token snapshot and deploys its exchange with nonce 1. The runner checks both the creation return bytes and the installed code. The 16-method image deploys 1,039 bytes for 277,827 gas. The full V1 image deploys 12,440 bytes for 2,734,471 gas. The scope and dispatch tables differ, so these deployment figures describe two different products.

The [matched table](gas.tsv) contains 134 transactions on each implementation, including 75 successes and 59 reverts. Each transaction used less gas on the 16-method image in this run. All figures are receipt gas including intrinsic gas and refunds. A negative delta denotes lower cost on this image. The table counts nested balance queries and logs. The result field contains the first returned word in decimal, `ok` for an empty success or `revert` for an empty revert.

| Scenario | Calls | Reverts | 16 methods | Full V1 | Delta |
|---|---:|---:|---:|---:|---:|
| Fresh state | 9 | 1 | 239,939 | 249,759 | −9,820 |
| Setup and getters | 13 | 5 | 349,913 | 423,846 | −73,933 |
| Prices using the deployed ERC-20 | 64 | 37 | 1,742,868 | 1,844,601 | −101,733 |
| LP ledger after funding | 28 | 4 | 885,522 | 920,818 | −35,296 |
| Synthetic token replies | 20 | 12 | 1,602,421 | 1,629,520 | −27,099 |

For the first successful setup, the two receipts charged 65,803 and 132,197 gas. The new layout derives metadata from the initialized token slot. V1 writes three additional fields. With ETH reserve 10¹⁸, token reserve 3 × 10²⁰ and amount 10¹⁵, all four price queries succeeded.

| Query | 16 methods | Full V1 | Delta |
|---|---:|---:|---:|
| getEthToTokenInputPrice | 28,623 | 30,484 | −1,861 |
| getEthToTokenOutputPrice | 28,607 | 30,863 | −2,256 |
| getTokenToEthInputPrice | 28,601 | 30,577 | −1,976 |
| getTokenToEthOutputPrice | 28,607 | 30,886 | −2,279 |

## What is checked

The runner uses an ordinary account as the setup caller. It checks zero and dirty addresses, attached ETH, repeated initialization, metadata before and after setup, and preservation of an earlier approval. It compares raw responses, receipt status, full logs, nested call shapes and results, then checks the tracked storage slots, getters, ETH balance and live token balances after each transaction. It exercises every zero-value transaction separately under `STATICCALL` from the same caller before mining the ordinary call. Static probes use a temporary caller override and contribute no gas to the table. A write violation is distinguished from an explicit revert, including delegated transfers with funds but insufficient approval.

Real token transfers fund the reserve. The runner sets ETH balances directly because the 16 methods do not provide liquidity entry points. The four arithmetic checks use [independent integer formulas](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/exchange_price.py), including overflow bounds and exact-output rounding. They cover empty and one-sided reserves, positive trades, zero and excessive amounts, short calldata, trailing bytes and attached ETH. The trace checks the external `STATICCALL` target, sender, exact `balanceOf(exchange)` bytes, errors and replies. A separate snapshot replaces the token code to exercise replies of 0, 31, 32 and 33 bytes, explicit rejection and a forbidden write. The latter consumes all gas forwarded to the token, so its receipt depends on the 300,000 transaction gas limit. The original token is restored afterwards.

The funded [LP history](../v1-lp/README.md) uses the same synthetic supply and finite set of balances and allowances in both storage layouts. It seeds the LP fields directly with `anvil_setStorageAt`. The pool's setup state and reserves persist. A final real quote in each direction checks that the LP operations preserved the reserves. No factory deployment or add-liquidity history is assumed.

## Differences

The [separate table](differences.tsv) excludes eight cases from matched costs. Before setup all four queries revert. V1 skips the token call, while the new code calls the zero address and rejects its empty reply. For the 31-byte mock reply ending in `2a`, historical V1 quotes as if the returned word were `0x2a00`. The rebuilt code rejects the short reply. These observations apply to the specified mock and historical image.

Twelve additional decoder probes use `eth_call` only. Both reject dirty addresses in all six tested methods and reject `setup` without an argument. For `balanceOf`, `allowance`, `approve`, `transfer` and `transferFrom` with the final word omitted, V1 accepts the implicit zero word. The new image enforces minimum calldata size. Those raw probe results appear under `probes` in the record and have no receipt gas measurement.
