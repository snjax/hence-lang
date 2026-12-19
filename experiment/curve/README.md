# Curve StableSwap 3pool, 2020

Local experiment with full pool DAI, USDC and USDT. Four builds of one contract are compared. In all builds, 38 has external functions, 11 events, and one constructor. `build.py` checks require ABI to match without compiler gas estimates. Bytecode for comparison is collected from the source. The code match at Ethereum was not verified.

## How to reproduce

From the `experiment` directory, launch `./curve/run.sh`. You will need Bash, uv, Anvil and Lean from `lean-toolchain`. Measurements were obtained from uv 0.11.28, Anvil 1.8.1 (982849d3) and Lean 4.35.0. You need the Internet to download Python and libraries. The experiment uses only the local RPC on the 127.0.0.1 temporary port.

The script creates a temporary environment with CPython 3.8.20 and packages from `requirements.txt`, repeats the build and measurements in a separate directory, and compares all `.hex` and `.json` files by byte with the saved ones. Then `lean -j 2 curve/Lowering.lean` is executed. The temporal environment is removed. For one proof check, the last command from the `experiment` catalog is sufficient.

## What's changing?

1. **baseline**.The original [StableSwap3Pool.vy](https://github.com/curvefi/curve-contract/blob/574f44027d089de0eac765f5a74ea5ae96aba968/contracts/pools/3pool/StableSwap3Pool.vy) is assembled by [Vyper 0.2.4](https://docs.vyperlang.org/en/v0.2.4/compiling-a-contract.html) for the purpose of Istanbul. The script checks both bytecode types against the results of the regular CLI.
2. **math**. The `specialize` function in `build.py` deploys the normalized reserve calculation and the internal product for the three coins. Multipliers constant in the Newton cycle are calculated once. The order of integer divisions is preserved. The parameters of scale, denominator fee and iteration limit are read from `../generated/curve.json`. Verification requires historical significance. This experiment uses the original Vyper as the basis. The total behavior of the pool is not synthesized from three parameters.
3. **stack**. Prior to the allowance of the symbolic marks, the linker replaces the templates of the ADD, SUB, MUL and DIV being checked, directs arithmetic errors to the total empty REVERT, and uses PUSH0. Instruction boundaries check finds 26, 57, 65 and 51 entry respectively. Positions saved in `build.json`.
4. **candidate**. For five functions with a common lock, [TLOAD and TSTORE](https://eips.ethereum.org/EIPS/eip-1153) of Cancun is applied. The lock is still released at the exit of each successful call. This means a separate pool depot without a proxy and someone else’s code that changes its transient storage.

The final bytecode for deployment is stored in `init.hex`, the executable code in `runtime.hex`. The other three variants use the prefixes `baseline.`, `math.` and `stack.`. Files contain the hex string with 0x. All SHA-256 source hashes, bytecode Keccak-256 hashes, parameters and versions are listed in `build.json`.

## Measurements

Each build unfolds in its own pure [Anvil](https://getfoundry.sh/anvil/reference/) with the `--hardfork cancun`. The order of transactions, timestamps, addresses and call inputs are the same. The initial state contains a million units of each coin, the bits 18/6/6, A = 2000, fee = 4 000 000 and admin_fee = 5 000 000 000 at the denominator 10¹⁰. These are the parameters of the stand.

All lines contain the gas cost from the receipt, including the base transaction cost and calldata, including returns. `get_dy` is the transaction sent, although usually the quote is received with a free RPC request.

| Operation. | baseline | math | stack | candidate | Savings |
| --- | ---: | ---: | ---: | ---: | ---: |
| Deplete pool | 4 853 946 | 4 893 862 | 4 372 112 | 4 362 370 | 10,13 % |
| First deposit | 299 966 | 298 856 | 298 326 | 296 323 | 1,21 % |
| Quote 1000 DAI → USDC | 49 629 | 48 555 | 46 893 | 46 893 | 5,51 % |
| Exchange 1000 DAI → USDC | 111 940 | 110 830 | 109 054 | 107 051 | 4,37 % |
| Exchange 75 000 USDT → DAI | 117 025 | 114 717 | 112 582 | 110 579 | 5,51 % |
| Deposit of one coin | 163 630 | 156 706 | 154 122 | 152 119 | 7,04 % |
| Unbalanced withdrawal | 146 120 | 139 196 | 136 610 | 134 607 | 7,88 % |
| Single coin output | 124 562 | 122 290 | 119 020 | 117 017 | 6,06 % |
| Executable code size, byte | 21 199 | 21 384 | 18 933 | 18 888 | 10,90 % |

In the first exchange, `get_dy` returns 999 599 501, and the buyer receives 999 599 500 of the minimum USDC units. Both values match with the original and independent integer calculation `quote` in `bench.py`. In the source, the quotation holds the fee after the transition to USDC accuracy, the exchange holds it until this transition.

## What's tested

Each build accounts for 34 transactions to the post-deploy pool, including four expected reverts. After each step, the status, result or error data, the external call tree without gas fields, the order and contents of the logs, reserves, user and pool balances, the LP release, and the roots of the repositories of all five contracts are compared. 144 quotes in six directions in two states and 23 call read functions are further verified. The data is stored in `results.json` and `observations.json`.

`fixture.json` saves the context for replaying the quote. `swap.json` stores data from the first exchange, including bytecode of the two participating tokens affected by slots before and after the call and receipt logs. A set of slots tokens is obtained through prestateTracer and is designed for a specific call.

The `Lowering.lean` file reads from `runtime.hex` on one sample of four templates and a common error handler. In the analysis, lists of bytes are built. The Lean kernel checks the equality of explicit lists and proves for all input word pairs the correctness of the arithmetic being checked, including the preservation of the stack tail or revert. The model covers the instructions of these fragments, assumes correct input, sufficient gas and free space in the stack. The connection of bytes to a file is based on its reading during elaboration. The positions of the remaining entry points are checked by Python. The general equivalence of the builds, the correctness of the compiler, and the transfer of locks to transient storage are not proved by these theorems.

According to [pool-configure](https://github.com/curvefi/curve-contract/blob/574f44027d089de0eac765f5a74ea5ae96aba968/contracts/pools/3pool/pooldata.json), the LP token is [CurveTokenV2](https://github.com/curvefi/curve-contract/blob/574f44027d089de0eac765f5a74ea5ae96aba968/contracts/tokens/CurveTokenV2.vy). Three copies of the same contract model the base coins. Their approval is the maximum. The branch measuring the actual receipt of USDT is executed, but the fee of the token itself is zero. Other coin implementations, callbacks, reentrancy, and dependence of an external contract on available gas have not been investigated here.

Curve.Fi sources are accompanied by [terms and conditions](https://github.com/curvefi/curve-contract/blob/574f44027d089de0eac765f5a74ea5ae96aba968/LICENSE), a copy in `LICENSE.3pool`. Materials collected for a local experiment. No distribution rights are granted.

The script also checks for a negative example. A temporary copy of the executable code at 308 gets LT instead of GT in addition check. Lean rejects both the expected list of bytes and the derivation of the `add_checked` theorem itself. The preserved artifacts do not change.
