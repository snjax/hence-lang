# Uniswap V1 Exchange

This compares two implementations of a V1 exchange contract, both deployed locally from the creation code, and the tests involve two pools of different tokens, including one exchange transaction via ETH.

| Measurement | Uniswap V1 | Yul | Savings |
|---|---:|---:|---:|
| Runtime size in bytes | 12 440 | 3 768 | 69,71% |
| Gas of a single Exchange deployment | 2 734 471 | 866 497 | 68,31% |
| Gas 23 operations for which assembly was selected | 1 618 712 | 1 557 554 | 3,78% |
| Gas 23 transactions with other reserves and amounts | 1 618 952 | 1 557 794 | 3,78% |
| Gas 228 operations in six additional profiles | 15 750 464 | 15 064 758 | 4,35% |

In the main series, the first deposit consumes 118 286 → 117 865 of gas, re-input of liquidity 61 175 → 60 197, output 62 546 → 61 879. The exchange of ETH for a fixed input token consumes 44 072 → 42 519. The exchange of one token for another with a fixed output through the ledger consumes 95 458 → 89 231.

## Reproduction

You need Python 3.10+ with a standard library, Anvil 1.8.1 and solc 0.8.34 with commit 80d5c536. Python 3.14.4 and Linux x86-64 were used for the recorded report. The path to solc is set by the variable `SOLC`, by default `~/.svm/0.8.34/solc-0.8.34` is used. From the root of the project, execute

```sh
python3 -B experiment/uniswap/bench.py --check
python3 -B experiment/uniswap/capture_swap.py --check
python3 -B experiment/uniswap/matrix.py --check
```

The `--check` mode requires exact matching with the stored artifacts, including the compiler version. To re-record, remove this flag, leaving the order of commands. Scripts start and stop Anvil on the 127.0.0.1 temporary port. Access to an external network is not required at launch.

## Reference and assembly

The reference is fixed to the [Uniswap/v1-contracts, commit c10c08d of 24 January 2019](https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da). `upstream/` stores the unchanged [code](https://github.com/Uniswap/v1-contracts/blob/c10c08d81d6114f694baa8bd32f555a40f6264da/bytecode/exchange.txt), [ABI](https://github.com/Uniswap/v1-contracts/blob/c10c08d81d6114f694baa8bd32f555a40f6264da/abi/uniswap_exchange.json), [Vyper source](https://github.com/Uniswap/v1-contracts/blob/c10c08d81d6114f694baa8bd32f555a40f6264da/contracts/uniswap_exchange.vy) and GPLv3 licenses. `bench.py` checks the SHA-256 input files. `original.hex` contains the `eth_getCode` result after the published creation code has been deployed. The Vyper version for the old artifact was not installed. Matching a specific address on the main network was not verified.

In the `Exchange.yul.in` template, the agent implemented on Yul dispatching, LP-token, liquidity, exchanges, work with external contracts and ABI. The order and format of the Vyper storage keys are maintained. The `exactIn` and `exactOut` price calculation functions are taken from `../generated/uniswap-prices.yul`, the fee parameters are read from `../generated/uniswap.json`. For comparison with the historical contract, `build.py` checks the formulas for `Prices.yul.in` and fixes the 997/1000 ratio. In the absence of generated files, it is possible to run offline with these parameters and a template. In this mode, the origin of the formulas changes in the report.

`bench.py` compiles Yul for Cancun with optimization and 200 runs. The depth 0 variant uses the original selector order. Each option divides the sorted selectors by median into one level deeper. The criterion of choice is the minimum amount of the actual gas of 23 successful transactions, with the equality winning a smaller size. The series includes two liquidity deposits, one withdrawal, three LP-token operations, fallback and 16 exchange methods. The cost of deployment is listed separately. Setting up, filling the second pool and checking errors are excluded from the amount.

| The depth of the tree | Runtime, byte | Sum of gas |
|---:|---:|---:|
| 0 | 3 627 | 1 562 434 |
| 1 | 3 648 | 1 560 598 |
| 2 | 3 688 | 1 558 196 |
| 3 | 3 768 | 1 557 554 |
| 4 | 3 928 | 1 557 613 |
| 5 | 3 968 | 1 557 633 |

The search stopped after two steps without improvement. Depth 3 gives a minimum in this sample. For a contract with a small number of calls, a shorter build can pay off faster. `Exchange.yul`, `creation.hex` and `runtime.hex` match the winner. `results.json` shows the sums, individual operations, SHA-256 of the binary data, and each set of observations compared.

## How the check is arranged

- Both runs use one snapshot of the initial state, the same addresses, senders, transaction numbers, ETH, calldata, and order of action. Anvil selects Cancun, zero gas price, initial 1 800 000 000 time and 1 second interval between blocks. `gasUsed` is measured from the receipt, including the base transaction cost, calldata and the gas returns applied. Zero price separates the change in ETH balances in the semantics of the contract from the gas cost.
- `Fixture.sol` specifies the same minimum registry for all variants with an `setup` call and two instances of one test ERC-20 with a Boolean response. Both exchanges are deployed directly. The measurement does not include the proxy and the historical process of releasing pools through the factory. When exchanged between pools, two copies of the same version of Exchange work in one run.
- Each transaction compares success or revert, return or error data, source addresses, topics, order, and log data. The `eth_call` response is checked against actual call data via `debug_traceTransaction`. The nested call tree is compared without `gas` and `gasUsed` fields, including call type, addresses, amount transferred, and data. After each transaction, `storageHash` of both Exchange, both tokens and the ledger, ETH balances of participants, reserves, LP balances, permissions and public fields are checked.
- The main scenario also checks self- and zero-sum transfers, 13 rejected transactions, and 96 calls of four quotes for an empty, filled and trading pool. A separate series checks the exact division, in which the price of a fixed output in V1 still increases by one.
- The `matrix.py` repeats the runtime check for six fixed seed, with different reserves, amounts and rates of the two pools. For each profile, there are direct and reverse routes, entry points and exits with the exact amount. Return to ETH and spend LP allowance to zero. The `matrix.json` file shows successful calls to all 34 methods, fallbacks, and all 6 event types. Selectors, types and sizes of static ABI-words, indexed parameters and log data are checked. Of the 228 comparable transactions, the savings on profiles are 4,32-4,37%. The share of two-step exchanges in this series is higher than in the build selection series.
- `fixture.json` contains a state for four quotes after the first deposit, including executable code and test token storage. `capture_swap.py` re-deploys both versions and writes the same `swap.json` for `ethToTokenSwapInput`. The `balance` field already includes the received 0.1 ETH, and `token.slots` and `token.afterSlots` specify the state of the token before and after the exchange.

## Boundaries of results

This is a differential experiment on specific bytes and transactions. It does not prove equivalence for all states and all external contracts. Used regular recipient accounts, sufficient gas limit, ABI-encoded inputs and test tokens without fees and callbacks. The results do not cover non-standard tokens, arbitrary callbacks, gas shortage behavior and arbitrary incorrect calldata. The savings combine the effects of manual implementation on the Yul, a modern compiler, Cancun instructions, and selector tree selection. The effect of generating formulas from Lean alone is not highlighted in this formulation.
