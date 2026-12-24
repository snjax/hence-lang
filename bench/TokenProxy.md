# Update ERC–20 on Anvil Cancun

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_proxy.py) checks the [Open Token](../examples/tokens/OpenToken.hence) to [Open Two](../examples/tokens/OpenTwo.hence) update via a single proxy. Both implementations have an emission of 10²⁴ units and 18 decimal places. The name and symbol change. [Table](results/token-proxy.tsv) includes 115 transactions to proxies, of which 60 is successful. Four additional calls from the zero address are only verified via `eth_call`.

## Reproduction

From the root of the repository with [locally](README.md#conditionalities) installed, execute the commands below. The first command assembles the package, the second reproduces the measurements on Anvil 1.4.4 and compares them with the table. Without the `--check`, the second command prints the measurements. There is an `--output` to write the new table.

```sh
python3 scripts/token_proxy.py examples/tokens/OpenToken.hence examples/tokens/OpenTwo.hence \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 -o .work/TokenProxy
python3 bench/token_proxy.py .work/TokenProxy --check bench/results/token-proxy.tsv
```

Three CREATE transactions with nonce 0, 1, 2 put bytes from the package to addresses from `plan.json`. The total flow rate is 518 064 gas. A call with a one-point limit less than expected is checked in a separate snapshot for each CREATE. The test compares the established code, price, the absence of token issuance from implementations and the only release event from the proxy.

| Role | Runtime bytes | gas |
|---|---:|---:|
| Open Token | 709 | 206 504 |
| Open Two | 709 | 206 480 |
| proxy | 123 | 105 080 |

## What's being tested

- For both versions, all nine token methods are invoked. [The whole model.](../experiment/erc20/scenario.py) specifies expected balances, allowances, responses, typed errors, and events. After each transaction, all 4 balances and 16 permissions for three participants and zero address are verified via ABI and direct read slots. In both implementations, the same slots and slot versions remain empty.
- Before `upgrade()`, one owner has two permissions with 97 residues and 2²⁵⁶-1. The change in implementation saves them and balances, changing the marker in slot number 2²⁵⁶-1 from 0 to 1. The test checks for failure when requesting 98, revert when incorrect recipient after trying to write off 97, subsequent full debit and spending unlimited allowance without reducing it. Re-update is idempotent. The administrator can update the implementation at zero msg.value, the third-party address receives an empty revert.
- The tracks confirm the address and arguments of each DELEGATECALL, complete answers and bounces, including 100-byte errors. `upgrade()` has no delegation. All calls without ETH are further verified via STATICCALL. For this sample, the temporary code at the caller's address is given only in `debug_traceCall`. The three-contract code is not changed.
- Measurements refer to this package, specific history and transactions without an access list.The script runs bytes on EVM and does not verify the Lean certificate itself.

## How to read gas

`version` specifies the version before entering the method. The price on the `receipt` receipt is `intrinsic + proxy + delegate − refund`. Prices are calculated from the execution path, calldata sizes and memory, slots values before the call and transition of the model. The script checks them against the track and receipt. In the `doubleClear` string, balance and allowance are simultaneously zeroed. The return is limited to a fifth of the price and equals 8 821 instead of 9 600.

For every success, the `minimum` is a proven gas limit threshold. In the same state, through the `debug_traceCall`, success on the threshold and failure one unit below are reproduced. The first `upgrade()` has both numbers equal to 43 232. The 23 332 re-flow has a minimum limit of 23 433 due to the requirement to have more 2 300 before SSTORE. In delegated calls, rule 63/64 is additionally taken into account.

## Comparison with solc, Solar and Lithe

[Summary table](results/token-proxy-comparison.tsv) gives the prices of individual CREATEs and groups of transactions. [Operational table](results/token-proxy-calls.tsv) shows the best price for each transaction and the appropriate setup in two modes. [Data data](results/token-proxy-configs.json) contains the length and SHA-256 of each array of bytes of creation and execution, the tool version, gas and order of calls. All builds have the same observed results throughout history.

| Verification | Package | The best build with a common proxy | The best complete build of the Solidity |
|---|---:|---:|---:|
| Three CREATEs | 518 064 | 529 108 | 531 112 |
| 115 calls | 3 671 006 | 3 675 434 | 3 677 323 |
| The whole history in one setting | 4 189 070 | 4 210 728 | 4 214 621 |

On the overall proxy, the 90 package has wins, 6 draws and 19 losses from 115 calls. All 57 successful token calls are cheaper than each competitor for the same input, including `name()` with a one-gas advantage. The three successful `upgrade()` calls have the same cost for everyone. Loses are due to ETH bounces, empty and short data, non-zero senior address bits, and an invalid address in `approve`. The greatest excess is equal to 61 unit of gas in transmission ETH. Compared to the fully compiled 103 triples of wins and 12 losses. All losses also refer to failures, a maximum of 44 gas. These numbers refer to these calls and tool versions.

[comparison](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_proxy_compare.py) uses [FixedToken.sol](FixedToken.sol) and [FixedToken.lithe](FixedToken.lithe). Before assembly, `source` replaces the name and symbol constants and removes the constructor that issues the tokens. The only release makes a proxy. The script checks selectors, CREATE addresses, no re-release, and slots status. Each unique three contracts unfold from scratch. The comparison stops at the first discrepancy with the model, including when the revert bytes or events differ.

- In `shared` strings, all 17 variants use one proxy from the package and the same 18-byte installation code for each implementation, adjusted for length. This compares the cost of implementations themselves, including storing runtime on the network.
- In `compiled` rows, all three contracts, including [Solidity proxy](TokenProxy.sol) and bootloaders, are compiled with a single solc or Solar setting. Proxy directs calls to only two known implementations. The response window in 100 bytes is sufficient for a given ABI. Self-assembly of proxy on Lithe is not included in this test. Both implementations of Lithe are verified in `shared`.
- Used solc 0.9.0 through legacy and viaIR without CBOR, Solar 0.3.1 for gas and size purposes. For each pair, `runs`, 200, 10000 and 1000000 are tested. Lithe 0.7.0 compiles for Prague. All calls are executed on Cancun with the same gas limit. Binary identical builds within the same mode are measured once. Along with the original package, different three contracts have been tested by 24.
- For each group, the cost of one assembly is first summed up and then the minimum is selected. `candidate_minus_best` is less than zero when saving. `wins`, `ties` and `losses` counters are compared to the minimum for each transaction separately. When the minimums match, one of the settings is indicated. `revert` includes all failures, `upgrade` only successful updates. `total` corresponds to exactly three CREATE and 115 transactions, without weighing the frequency in the real network.

To play after creating the package, execute the first command. The second checks the consistency of the stored numbers and recalculates the tables without compiling and running Anvil. The `--write` key, when fully run, records the measurements again.

```sh
python3 bench/token_proxy_compare.py .work/TokenProxy
python3 bench/token_proxy_compare.py --offline
```
