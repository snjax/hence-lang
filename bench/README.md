# Comparison of bytecode on Cancun

> **A record of the compilers before [Core](../design/Core.md).** They are no longer in this repository. The programs and sources that this page names are those of [0.1.0-alpha.3](https://github.com/snjax/hence-lang/tree/v0.1.0-alpha.3). The present comparison is in the [gas guide](../docs/gas.md).

The [original tables](results/README.md) cover eleven profiles and record bytecode hashes and tool versions. To check the [gas guide](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/gas.md) on alpha.3, run `python3 -B website/gas.py --qualify` from the repository root. It checks recorded receipts. Fresh measurements require Anvil and the relevant compilers.

## Reproduce the historical inputs

The original [formulas](../examples/ProRata.hence) and [per-account examples](accounts.md) used `Nat`. The recorded inputs include the exact source bytes. The alpha.3 spelling `UInt` changes those bytes, so the original offline comparison rejects a fresh alpha.3 build. Use a separate checkout at [`accd5113`](https://github.com/snjax/hence-lang/commit/accd5113eca8aa6055d0a0e945cd1135afd51057) to compare those snapshots. Keep its build cache separate too.

```sh
git worktree add --detach ../hence-bench accd5113eca8aa6055d0a0e945cd1135afd51057
cd ../hence-bench
lake build Hence.IR Hence.Examples.Binary Hence.Flash.GrantCode
lake env lean --run scripts/Emit.lean
for contract in ProRata Weighted Surcharge
do
    python3 -B scripts/formula.py "examples/$contract.hence"
done
python3 -B bench/report.py --offline
```

For the [account comparison](accounts.md#how-to-repeat-measurements), generate its four certificates in the same checkout. The historical research archive runs both offline checks during packaging. The [published alpha archive](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md) has a separate layout and replay procedure.

## Run the arithmetic benchmark

Measurements use local Anvil on Linux x86-64. Install Python 3.10+, curl, GNU tar and the Lean version in `lean-toolchain`. Run commands from the repository root.

```sh
python3 bench/toolchain.py
lake build Hence.IR Hence.Examples.Binary Hence.Flash.GrantCode
lake env lean --run scripts/Emit.lean
python3 bench/run.py --operation all --output .work/arithmetic.json --require-win
```

The first command downloads the compiler and Anvil editions to `.work/bench`. SHA-256 archives are checked prior to retrieval, programs during installation and each run. Re-start measurements are possible without a network. [Emit.lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/Emit.lean) generates two files per contract, such as `.work/add.creation.hex` and `.work/add.runtime.hex`. For one operation, specify `--operation add` (by default), `sub`, `mul` or `div`. In this mode, you can transfer another pair via `--creation` and `--runtime`. The format of both files is hex, the `0x` prefix is optional. The `--check .work/arithmetic.json` flag with the `--operation all` compares all the results with the previous report.

## Comparison of programs on DSL

Launch the `python3 bench/hence.py`. For each of the three [formulas](../examples), the command runs [compiler with Lean verification](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/formula.py), reads the resulting `creation.hex` and `runtime.hex`, and performs the same test for 17 settings of the other compilers. The `--check` flag requires the exact matching of existing files with newly verified compilation results.

For `ProRata`, the result fits into a word with large arguments, and the intermediate product may require more than 256 bits. All implementations divide the argument into the particular and the remainder to multiplication. The Python standard multiplies integers without bit limit and checks two adjacent inputs at the overflow boundary. In `Weighted`, division with rounding down precedes multiplication, so both sides of the transition between neighboring integer privates are checked. In `Surcharge`, the exact achievement of the maximum result and going beyond the word with an empty revert are checked. Each 10 method has four variants of additional data, two calls with ETH, 68 truncations and 34 unknown selectors. The `Surcharge` has four more overflow cases.

## Quotes and transactions in one contract

In `--quoted` mode, [stand](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/measured_compilers.py) collects `QuotedMarket` and compares it to [Solidity](fixed_profile/QuotedMarket.sol) and [Lithe](fixed_profile/QuotedMarket.lithe). Each variant receives two newly deployed ERC-20, initial reserves 1000 and 2000 and allowances on 500 units. Before replenishment, the stand checks the hidden selector and the revert of quotation and transaction with an empty first reserve. In the history of 19 transactions. Before each of the nine exchange attempts, a separate transaction calls `quoteX` or `quoteY` with the same amount. This includes the base transaction cost and cold reads. Token deployment, replenishments and permissions are excluded from the amount.

The stand checks the maximum payment by brute force of permissible integer values, compares the answers of tokens and checks on the track that the quote only reads the transaction lock. After the measurements, individual contracts check for both quotes to fail during the trade, overflows, and wrong length responses.

```sh
python3 bench/measured_compilers.py --quoted --check
python3 bench/measured_compilers.py --quoted --package .work/MarketFlow/package --check
```

The first command assembles a package of DSL with 100 call predictions equally across four methods. The second checks the [ready-made package with a certificate for two tokens](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/README.md#quotes-and-transactions). Replace `--check` with `--write` to write the results in `bench/results/quoted_compilers`. In `settings.tsv`, one line corresponds to one compiler setting. In `minima.tsv`, each row selects the best build for the entire group of transactions. Lines `quotes` and `sells` take into account successful and rejected calls. In `calls`, a hidden selector call is added. `--distinct` modes and no contract selection still measure ten `DistinctMarket` and `MeasuredMarket` calls.

## Conditionalities

* On [solc](https://docs.soliditylang.org/en/latest/using-the-compiler.html) 0.9.0, optimization with and without `viaIR` is enabled, CBOR and metadata hash are disabled. [Solar](https://github.com/paradigmxyz/solar/releases/tag/v0.3.1) 0.3.1 operates in `gas` and `size` modes. The compiler warns that code generation is experimental. Both receive one Solidity file, Cancun target and runs 1, 200, 10 000, 1 000 000 values.
* The [Lithe](https://github.com/celestiaorg/lithe/releases/tag/v0.7.0) 0.7.0 uses the earliest available Prague target. The manually edited code installed runs on the same Cancun as the other variants. Compatibility is tested on specific example paths.
* The [Anvil](https://github.com/foundry-rs/foundry/releases/tag/v1.4.4) 1.4.4 starts on the loopback. All options start with a single picture. In a control transaction to an address without a code, the value should be 21 000 plus [4 for zero and 16 for non-zero bytes](https://eips.ethereum.org/EIPS/eip-2028). This is important for short functions. In the local Anvil 1.8.1 with the name of the fork Cancun, the consumption on short functions coincided with the [Prague-minimal](https://eips.ethereum.org/EIPS/eip-7623), which eliminated the difference between implementations.
* In the report, `deploy` and `gas` are equal to the full `gasUsed` of the receipt. `execution` to call is obtained by subtracting 21 000 and the calldata price. All different bytecode pairs are measured separately. For the same pairs, the report stores a list of all settings. You can see the first one in the table.
* These measurements verify specific transactions. Generalizing to arbitrary inputs requires a separate theorem.

## Arithmetic uint256

In each contract, one external pure function from two `uint256` returns `uint256`. Pair implementations on Solidity and Lithe explicitly check for arithmetic errors to return `REVERT` without data. In Lithe, an empty `deploy()` provides a failure when receiving ETH at the time of creation.

For each pair, the setup of the exact runtime, failure when creating with 1 wei and 119 calls are checked. The set includes 7 valid inputs, 4 valid tails, 4 arithmetic errors, 2 ETH calls, all lengths from 0 to 67 bytes and 34 unknown selectors. Expected results are calculated independently over integers Python. `eth_call`, receipt, response or error data from `callTracer`, void logs and no enclosed calls are checked.

The cells have a minimum for each metric for all the settings of the compiler, and the order of values is runtime bytes, full creation gas, full gas of that call.

| A call | Lean IR | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| `add(1, 2)` [Solidity](Add.sol), [Lithe](Add.lithe) | 43 / 62 607 / 21 433 | 75 / 69 667 / 21 521 | 48 / 63 689 / 21 456 | 58 / 65 970 / 21 467 |
| `sub(2, 1)` [Solidity](Sub.sol), [Lithe](Sub.lithe) | 45 / 63 039 / 21 439 | 74 / 69 451 / 21 518 | 51 / 64 337 / 21 459 | 60 / 66 402 / 21 470 |
| `mul(2, 3)` [Solidity](Mul.sol), [Lithe](Mul.lithe) | 50 / 64 121 / 21 460 | 126 / 80 691 / 21 619 | 58 / 65 849 / 21 496 | 75 / 69 650 / 21 504 |
| `div(7, 3)` [Solidity](Div.sol), [Lithe](Div.lithe) | 42 / 62 391 / 21 432 | 73 / 69 235 / 21 517 | 48 / 63 689 / 21 462 | 78 / 70 298 / 21 481 |

The `--require-win` checks for strictly lower consumption on successful creation and on each of 11 successful inputs against each of 17 settings. In the console, the `call` shows the total expense of the first successful call, the `exec` shows a portion of it after subtracting the base cost and the calldata. Columns `value exec` and `unknown exec` contain the same value for the first failure in each group. The Solar is cheaper at these inlets. For example, to add, performing with ETH and with an unknown selector costs 20 and 53 for Solar versus 81 and 81 for Lean IR. All measurements in JSON are ordered by [cases](run.py).

## FixedToken

```sh
python3 backend/generate.py
python3 bench/erc20.py --creation backend/token.creation.hex --runtime backend/token.runtime.hex \
  --output .work/token.optimized.json --require-group-win --require-call-win
python3 bench/erc20.py --output .work/token.original.json
python3 bench/erc20.py --check .work/token.original.json
```

[Generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/generate.py) checks for new bytes to match files in `backend/`. The `--write` is used to re-record. In the new implementation, nine selectors have different senior five bits. The manager takes these bits as a table index on the 32 cell and compares the entire selector in the selected branch. Without explicit paths, the test compares the SHA-256 [creation-code](../experiment/token/creation.hex) and [runtime](../experiment/dispatch/erc20.runtime.hex) to the [certificate](../experiment/token/README.md). `matches_fixed_digests` refers only to the original pair. The original pair certificate does not apply to new bytes.

[Solidity](FixedToken.sol) and [Lithe](FixedToken.lithe) implement the same set of nine methods. Both versions allow fast paths for zero translation and self-translation. Checks of the initial balance, infinite allowance and error priority are saved. The participant at zero address always has zero allowance, so with a positive amount, the limit check first works. Issue 10²⁴ limits the amount of balances and allows you to use unchecked and Uint.wrappingAdd.

In [two-sequence](../experiment/erc20/scenario.py), code after installation, answers, errors, logs and slots are checked from the fresh state after each action in [local network](../experiment/erc20/chain.py). The table separately summarizes gasUsed 28 successful write method calls, 12 reads, and 47 failures. All 87 transactions are in equilibrium within their group. Another 4 calls from zero address are checked through eth_call without gas measurement. Zero creator with and without ETH is verified via eth_call on a separate snapshot with a top-up of up to 1 wei. From a conventional creator with ETH, a real failure with empty data is checked.

In a separate image, 694 checks ABI through `eth_call` are added, without being included in the gas sums. For all nine methods, the usual call and tail call are checked, each length is shorter than the minimum, replacing each selector bit one by one. Another 32 treatments with an unknown selector and full arguments cover all indices of the table.

| Source | Runtime, byte | Creation | 28 records | 12 reads | 47 failures |
| --- | ---: | ---: | ---: | ---: | ---: |
| backend | 709 | 231 713 | 1 026 171 | 276 750 | 1 069 593 |
| experiment | 999 | 293 955 | 1 028 508 | 277 508 | 1 071 388 |
| solc | 1 335 | 367 312 | 1 035 151 | 279 925 | 1 077 302 |
| Solar | 737 | 238 113 | 1 027 870 | 277 056 | 1 070 789 |
| Lithe | 765 | 244 172 | 1 027 055 | 278 426 | 1 071 602 |

Minimums are taken separately for each column. `--require-group-win` requires a strictly lower creation cost and the sum of each group relative to all settings solc, Solar, and Lithe. All 40 successful transactions in a new implementation are cheaper than each setup. The minimum difference was a unit of gas for `name()`, where the flow rate of 21 159 versus 21 160 for Solar. Among the failures of the new version is cheaper than 29 from 47, the largest lag of 61 gas. In JSON, you can see the results of every configuration and transaction.

## General checks of pools

Before a series of measurements, [stand Anvil](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1.py) compares bytes of code for each address through `eth_getCode`, the initial balance of the token through `eth_getStorageAt`, and allowances through `allowance`. After a nested transfer fails, the track must contain exact `ERC20InsufficientAllowance` or `ERC20InsufficientBalance` bytes with actual arguments, and the external call must end with an empty `REVERT`. Status and addresses are taken from the same run. In both pools, for one operation, each token is debited no more than once, so the balance and allowance after the revert allow you to recover the input data of the unsuccessful transfer.

A separate snapshot checks for reading block during `seed` and sharing. In this image, instead of tokens, local stubs are running, calling `totalShares()` through `STATICCALL` each time the pool is rotated. Each such call should return an empty `REVERT`, and reading after the operation is completed should return the exact number of shares. The stubs always confirm the translation. After checking, the stand restores the picture and measures the gas with real tokens. This separate test tests one reading method in two scenarios. The universal statement of all input data is verified in Lean.

## Two tokens and one V1 liquidity provider

```sh
python3 backend/v1.py
python3 bench/v1.py --require-group-win --require-call-win --output .work/v1.json
python3 bench/v1.py --check .work/v1.json
```

[Profile DSL](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Contracts/V1.lean) defines nine methods. Both sides of the exchange use [FixedToken](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/token.runtime.hex). The provider can open the pool once. There are no routing, additional deposits, withdrawal and transfer of shares. The three implementations use the same profile and storage sizes. [Beckend](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/v1.py) generates bytecode and [Lean](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/V1/Code.lean) byte list. [Solidity](V1.sol) uses manual calls via assembly, [Lithe](V1.lithe) uses [continuation](https://lithe-lang.org/language/continuations) with explicit handling of unsuccessful calls. Failure is checked when creating with ETH. The actual deploy is measured. For further calls, the same runtime is installed on the local network at 256, and two tokens at 30 and 40 with an initial balance of the creator 10²⁴. These addresses are given in the DSL profile.

The code is designed for tokens with a fixed offer of 10²⁴ and full provision of reserves. Two reserves take up 128 bits in slot 0, the initial amounts are stored in slot 1, the address of the sole provider in slot 2. For inputs from 2¹⁶¹ and positive reserves, the fixed input quotation is equal to the output reserve minus one. The code limits only the argument of the formula. The entire amount requested is transferred to `transferFrom`. Such transfers are unsuccessful with the said offer and their gas cost is excluded from the amounts. Transient storage locks are also checked when reading. It is installed before the first external call, stored at the second and removed at a successful exit. In the case of revert, the effects of nested calls are also canceled.

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1.py) opens a pool with reserves 20×10¹⁸ and 37×10¹⁸, then performs four exchanges in both directions with fixed input and output. The price limits match with the quotations calculated independently in Python over integers. Each call is checked for return, composition and order of ABI-data enclosed calls, logs and status. Checked revert of the first transfer and allowance expense in case of failure of the second. Separately, all calldata truncations, unknown selectors, tails, ETH value, senior address bits, exact division at fixed output and boundary 2¹⁶¹ are checked.

| Source | Runtime, byte | Creation | 5 records | 5 reads | 11 failures |
| --- | ---: | ---: | ---: | ---: | ---: |
| backend | 767 | 219 114 | 403 246 | 119 848 | 305 373 |
| solc | 1 369 | 349 226 | 404 886 | 120 565 | 307 504 |
| Solar | 803 | 226 952 | 404 541 | 119 998 | 306 362 |
| Lithe | 1 159 | 303 981 | 406 957 | 120 631 | 307 038 |

The minimum of each column is indicated by settings. All ten successful transactions and eleven backend failures are cheaper than each of the 17 configurations. The minimum gap was 6 gases with the repeated `seed`. Measurements cover a particular sequence and do not in themselves confirm equivalence for an arbitrary state.

For context, [historic Uniswap V1](../experiment/uniswap/README.md) is deployed from published creation code, verified by SHA-256. The factory mimics the [local register](V1Registry.sol). On the same numerical reserves and volumes, the four quotes coincided and after each step the reserves were checked. The historical contract has another ABI and one side of the settlement uses ETH. Its runtime takes 12 440 bytes, deployment costs 2 734 471, registration and configuration separately 158 049. The initial deposit and four exchanges consume 115 007, 43 674, 53 047, 44 123 and 53 402 gas. These values are excluded from the `--require-group-win` test.

## StableSwap with three tokens

```sh
python3 backend/stable.py
python3 bench/stable.py --require-group-win --require-call-win --output .work/stable.json
python3 bench/stable.py --check .work/stable.json
python3 bench/stable_stress.py
```

[Stable profile](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Contracts/Stable.lean) covers one-supplier initial replenishment, six fixed-input exchanges, and three reading methods. There is no withdrawal of liquidity, transfer of shares, administrative fee of fees and deadline in the profile. [Generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/stable.py), [Solidity](Stable.sol), and [Lithe](Stable.lithe) use a single set of tokens with 10²⁴ emission and 18, 6, and 6 digit accuracy. Once the deployment is verified, the same runtime is installed in Anvil at 257, tokens at 30, 40, and 50. In the slot at the coin address lie the reserve in the lower 128 bits and the accumulated fee in the initial units in the higher 128 bits. The other address slots are empty. The last slot stores the number of shares and the address of the supplier.

Newton’s method offers a faster search for minimum integers D and Y. With each update, the exact inequality from [model](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/DSL/Examples/StableMath.lean) is recalculated. Two 256-bit words are used for this purpose, and if necessary, transfer to a third. With insufficient accuracy of prompts, the search continues by dividing the interval in half. If the given input sum reaches 2²⁴¹, it is enough to substitute Y = 1. Calling the token retains the original amount. [Checking with no clues](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/stable_stress.py) repeats the standard script and 100 exchanges on two versions of code with the same initial state. In both versions of the 98, the exchanges ended successfully and two gave the expected failure due to rounding. For each step, the state is verified by an independent integer implementation on Python.

[Measurement scenario](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/stable.py) compares ABI, results, token calls, events, and final state. Checked revert in case of failure of the third transfer, the price at the border of permissible and one unit higher, reading unused addresses, revert for incorrect encoding of the address and truncated requests. For unrealizable amounts near the thresholds 2¹²¹ and 2²⁴¹ and at a maximum of uint256, it is checked in which cases the pool reaches transferFrom. These samples are not included in the amount of gas. The last column covers three actual executable exchanges in a separate image, the first of which contributes 10²⁴ - 10¹² units of the B token.

| Source | Runtime, byte | Creation | 7 records | 3 reads | 13 failures | 3 major exchanges |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| backend | 1 667 | 413 592 | 648 990 | 70 489 | 434 361 | 331 263 |
| solc | 2 545 | 603 559 | 664 283 | 70 974 | 495 851 | 427 021 |
| Solar | 1 722 | 425 650 | 651 835 | 70 521 | 465 118 | 342 675 |
| Lithe | 2 240 | 537 704 | 660 731 | 71 162 | 482 590 | 370 729 |

Minimums are counted separately by columns. All 26 measured backend calls are cheaper than each of the 17 settings, including all 13 successful. On three major exchanges, the cost was 71 954, 112 972 and 146 337. The gain on the big `swapAB` was the 2 498 relative to the better setup of the Solar. These figures refer to the profile and scenario indicated. A different set of transactions, or a historical Curve contract, requires separate measurements.

## Several liquidity providers

```sh
python3 bench/liquidity.py --output .work/liquidity.gas.json
python3 bench/liquidity.py --check .work/liquidity.gas.json
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/liquidity.py) uses the same two tokens and four trade directions as V1. Two suppliers replenish the pool, transfer shares to each other and to themselves, repay the shares and re-create the pool after full exit. Both slippage boundaries, rounding up contributions and down payments, zero total payout revert, allowable one-way payout, direct donation and revert when the second token fails are checked. Separate checks include a 10³⁶ share issue limit and a revocation when entering back into reading and transferring shares.

[Solidity](Liquidity.sol) and bytecode address the balance of shares as `2 + uint160(lp)`. [Lithe](Liquidity.lithe) uses a built-in address map. The comparison is based on observed responses, embedded calls, events, and balances. Successful transactions in [table](results/calls.tsv) 20, failures in 27. Assisted status and boundary conditions checks are separate from the transactions being measured. The `--candidate-only` flag is only validated bytecode.

## Separate experiment with the order of opcodes

```sh
python3 bench/variants.py --profile stable --output .work/stable-variants.json
python3 bench/variants.py --output .work/variants.json
python3 bench/variants.py --check .work/variants.json
```

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/variants.py) collects alternatives in memory and leaves `backend/` files and proofs intact. **Certificates of this release apply only to `candidate` strings.** For each profile, the script recompiles all 17 settings, measures the normal and modified code under the same conditions, and stores hashes of both bytecode pairs. In pool experiments, `backend/token.runtime.hex` is always used to highlight the effect of changes in the pool itself. For all three profiles, the accelerated code is included in `candidate`. The `experimental` lines restore previous versions for comparison.

| Profile of experimental | Runtime, byte | Creation | Records. | Reads | Revert | Major exchanges |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| FixedToken, former code | 725 | 235 169 | 1 026 171 | 276 782 | 1 069 593 | — |
| V1, former code | 765 | 218 670 | 403 236 | 119 848 | 305 387 | — |
| Stable, old cycle | 1 679 | 416 186 | 649 389 | 70 489 | 434 849 | 342 650 |

* In the current FixedToken, one `MSTORE` records the length and data of the short strings `name` and `symbol` with a shift of 32 + length. After writing, `MSIZE` is 96. `name()`'s flow rate dropped from 21 175 to 21 159, one below the best setting of the Solar.
* In the current V1, a separate check of the occupied slot after checking the ABI gives an earlier failure when the `seed` is repeated. The price dropped to 23 650 against 23 656 from Solar. The first `seed` went up on the 10 over the previous code, creating on the 444.
* In the current Stable, stack permutations are reduced during 512-bit multiplication and comparison. When the clues end, the cycle immediately goes to divide the interval in half. Restored for comparison, the previous version spent 116 921 on a large `swapAB`, 1 451 more Solar. Separately, on the 100 steps, the results of the previous version are checked with the Python model and the option without prompts. These steps are not included in the gas results.

[Verification](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/compare.py) requires a strict payoff relative to each compiler when creating and by the sum of each group for both versions. The current versions further validated each of 63’s successful transactions in the three scenarios separately. This check can be enabled by the `--require-call-win` flag in the `erc20.py`, `v1.py` and `stable.py`. The 18 token of 47 fails more expensive than the best competitor. Other call sequences, compiler versions, and forks can change the result.
