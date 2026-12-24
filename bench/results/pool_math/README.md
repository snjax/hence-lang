# PoolMath

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/pool_math.py) deploys one contract with four methods. Each configuration has a separate snapshot of one local network Anvil 1.4.4 Cancun. [Solidity](../../PoolMath.sol) and [Lithe](../../PoolMath.lithe) perform the same operations with an empty revert in case of error. The average is calculated without overflowing even with two maximum arguments. The expected results yield integers Python of arbitrary accuracy.

The 17 [compiler](../../toolchain.py) is being used. The solc 0.9.0 includes legacy and viaIR, while the Solar has 0.3.1 gas and size modes. For both runs are 1, 200, 10 000 and 1 000 000. The Lithe has a 0.7.0 target Prague. Tests run its code on Cancun within the listed histories. Identical pairs of bytecodes for creation and execution are run once.

Each pair is created with and without nonzero ETH, followed by 488 transactions.

- 32's successful calculations include zeros, word boundaries, and translation when added to the middle numerator, and 16's calls have extra bytes after arguments.
- 24 arithmetic failures check for negative difference, sum overflow and dividing by zero, with and without tail.
- 272 truncations cover lengths 0-67 for each method. 8 more calls pass ETH, in 136 cases an unknown selector is used, including all single-bit changes to each selector.

The stand compares ABI, selectors, source and bytecode literatures from the certificate, checks `eth_call` responses and the tracing result of each transaction. There are no logs and nested calls, an exact result or an empty `REVERT`. The Hence package compares costs with `meter.json`. For the first query of each of the 26 groups, the stand separately checks the exact limit of gas and the stop with a shortage of gas while reducing the limit per unit. These 52 samples are excluded from the comparisons. The Lean proof check is performed by the package assembler.

`.frame` shows the execution gas under `(7, 3)` arguments without the base transaction price and calldata. That call is in the `.ok`. For groups, the sum of `gasUsed` and the minimum sum among the configurations of each compiler are given. Columns `wins`, `ties`, `losses` compare each transaction to the best alternative at the same input. Column `max_delta` shows the biggest difference between candidate minus best competitor within the group. JSON contains the costs of each call in the order of the `vectors` generator.

## Consistent search by four selectors

[Summary](linear/pool_math.tsv) · [All settings](linear/pool_math.json)

| Indicator | Hence | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: |
| Code of execution, byte. | 130 | 207 | 117 | 201 |
| Creation, gas | 81 423 | 98 211 | 78 609 | 96 897 |
| average | 111 | 209 | 114 | 122 |
| difference | 140 | 287 | 154 | 148 |
| total | 159 | 268 | 142 | 167 |
| ratio | 183 | 245 | 148 | 205 |

Creating more expensive than the Solar minimum by the 2 814 gas. The first two methods are cheaper than the best 3 and 8 gas alternatives, the last two are more expensive on the 17 and 35. In truncating arguments and handing over the ETH, the costs match with the better alternative. With an unknown selector and arithmetic errors, the price is higher by 6–52 gas.

## Calculated transition

[Multiplication.](multiply/pool_math.tsv) · [All settings](multiply/pool_math.json) · [Shift.](shift/pool_math.tsv) · [All settings](shift/pool_math.json)

The first version calculates the transition address as `28 + ((selector * 31) & 48)`, the second as `76 - ((selector >> 7) & 48)`. Both check the selector as a whole. The price of any failure depends on two bits of the route. With a length of less than four bytes, the stand complements the selector with zeros on the right, as does the `CALLDATALOAD`.

| Indicator | Multiplication. | Shift. | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: | ---: |
| Code of execution, byte. | 111 | 111 | 207 | 117 | 201 |
| Creation, gas | 77 311 | 77 311 | 98 211 | 78 609 | 96 897 |
| average | 141 | 139 | 209 | 114 | 122 |
| difference | 141 | 139 | 287 | 154 | 148 |
| total | 141 | 139 | 268 | 142 | 167 |
| ratio | 143 | 141 | 245 | 148 | 205 |

Creating is cheaper on 1 298 gas relative to Solar. In the shifted version, successful `difference`, `total`, `ratio` calls win 9, 3 and 7 gas from the nearest competitor. `average` is more expensive on 25. When the amount is overflowed, the shift saves 2 gases. In the remaining failures, the loss reaches 103 gas due to a delayed entry check.

## Shifting the arguments on the stack

[Summary](fast/pool_math.tsv) · [All settings](fast/pool_math.json)

With the previous choice of shift transition, the input parameters are separated by the flag of the incorrect call. At the end of each operation, the three causes of failure occupy adjacent positions on the stack. In a common block of two operations, `OR` is enough to combine the signs of failure. Self-embedded arithmetic fragments have retained the original agreement on the order of arguments. Lean verifies that both implementations correspond to the same expression.

| Indicator | New version | Previous shift | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: | ---: |
| Code of execution, byte. | 110 | 111 | 207 | 117 | 201 |
| Creation, gas | 77 095 | 77 311 | 98 211 | 78 609 | 96 897 |
| average | 136 | 139 | 209 | 114 | 122 |
| difference | 133 | 139 | 287 | 154 | 148 |
| total | 133 | 139 | 268 | 142 | 167 |
| ratio | 135 | 141 | 245 | 148 | 205 |

The deployment saves 1 514 gas relative to Solar. Compared to the best alternative for each input, the `difference`, `total`, and `ratio` save 15, 9, and 13 gas. `average` is more expensive on 22. Savings when overflowing the amount is 8 gas, failure with a negative difference costs the same, and when dividing by zero is more expensive by 5 gas. With an unknown selector, the loss reaches 10 gas, when the ETH is truncated or transmitted to 98.

A separate `python3 scripts/test_library_fast.py` command verifies the library with other signatures and multiplication in the transition calculation. The test then alters the five instructions of the execution code in turn, preserving the lengths and prices. For each substitution, Lean calculates the expected result of the original program and proves that the modified program at the same input produces a different result.

## Straight branch for the middle

[Summary](branch/pool_math.tsv) · [All settings](branch/pool_math.json)

The builder checks that among the four methods, one calculates the average with a non-zero selector, and the rest implement addition, subtraction or division with verification. For these three methods, the expression `selector & 48` must have three different non-zero values. The names and order of the methods are arbitrary. If conditions are not met, the compiler will try previous accommodation options.

For short data or ETH transmission, bytecode replaces the selector with zero. If the full selector is equal to the average selector, `JUMPI` skips the transition and the execution continues with the calculation of the average. Otherwise, the transition address is `95 - (selector & 48)`. Zero hits the revert, each of the three arithmetic branches compares all four bytes of the selector before the return. The PoolMath selectors `average` and `total` give the same mask bits. A full check remains necessary.

| Indicator | `--branch` | `--fast` | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: | ---: |
| Code of execution, byte. | 109 | 110 | 207 | 117 | 201 |
| Creation, gas | 76 867 | 77 095 | 98 211 | 78 609 | 96 897 |
| average | 111 | 136 | 209 | 114 | 122 |
| difference | 140 | 133 | 287 | 154 | 148 |
| total | 140 | 133 | 268 | 142 | 167 |
| ratio | 139 | 135 | 245 | 148 | 205 |

In this series, the deployment is cheaper than the best of the 17 settings on the 1 742 gas. All 48 successful calls, including the 16 with additional bytes, are cheaper than the nearest competitor by 2-9 gas. Compared to `--fast`, the savings in creation are 228 gases and in calculating the average 25 gases. Successful `difference`, `total` and `ratio` are more expensive by 7, 7 and 4 gases, respectively.

When the amount is overflowed, the gain from the nearest competitor is 1 gas, with a negative difference and a zero divisor, the loss is 7 and 9 gas. With unknown selectors, 7 transactions from 136 are cheaper than the best alternative, the rest of 129 are more expensive by up to 14 gas. The truncated arguments and transmission of ETH cost 80 the execution gas, on 49 above the minimum.

The `scripts/library.py` command chooses `--branch` by default, and the `--fast`, `--shift`, and `--standard` allow you to check the previous versions. For the `ratio` client library, the `--fast` option is saved in the example below.

## Relative selector mask

[Summary](relative/pool_math.tsv) · [All settings](relative/pool_math.json)

The `--relative` flag saves on subtracting and dividing the price of eight additional bytes of code. It is applicable when the conditions `--branch` are met and the expression `selector & 48` gives 32 for the mean and the sum, 48 for the difference and 16 for the particular. With other signatures, the compiler tries out the regular `--branch` and its spare versions.

The new transition address is `47 + ((selector XOR averageSelector) & 48)`. The location of the branches allows you to immediately go to the revert with a negative difference and complete the division without a separate jump. Full selectors are still compared in each branch. The Lean proof verifies the exact commands, the cost of the path, and the result for arbitrary entry.

| Indicator | `--relative` | `--branch` | solc | Solar | Lithe |
| --- | ---: | ---: | ---: | ---: | ---: |
| Code of execution, byte. | 117 | 109 | 207 | 117 | 201 |
| Creation, gas | 78 561 | 76 867 | 98 211 | 78 609 | 96 897 |
| average | 111 | 111 | 209 | 114 | 122 |
| difference | 132 | 140 | 287 | 154 | 148 |
| total | 140 | 140 | 268 | 142 | 167 |
| ratio | 128 | 139 | 245 | 148 | 205 |
| Negative difference | 118 | 133 | 263 | 143 | 126 |
| Overloading | 133 | 133 | 247 | 134 | 160 |
| Dividing by zero | 121 | 132 | 219 | 123 | 164 |

With the same code size as Solar, deployment is cheaper on 48 gas due to the four zero bytes in the creation data. The compact `--branch` saves 1 694 gas by default. If you only use successful splits, the price of moving to `--relative` pays off for the 154 call.

In this series, the `--relative` is cheaper than the best alternative on all 48 successful calls and 24 arithmetic failures. Of the 136 unknown selectors, the 44 is cheaper, the 92 is more expensive by up to 14 gas. All 280 short data calls or ETH are more expensive on 49 gas. A total of 116 wins and 372 losses. Their share depends on the chosen set of tests, which is dominated by ABI errors.

## Repeat from the root of the project

The hash of the certificate is also compared, and for each version, the compiler runs in a separate working tree, a stand in the current revision.

```sh
python3 bench/toolchain.py
for version in linear:a9729c5 multiply:c16783e shift:39b98af fast:0739de8 branch:08a3a76; do
  model=${version%:*}
  tree=../hence-$model
  git worktree add --detach "$tree" "${version#*:}"
  (cd "$tree" && python3 scripts/library.py examples/libraries/PoolMath.hence)
  python3 bench/pool_math.py "$tree/.work/PoolMath" \
    --source "$tree/examples/libraries/PoolMath.hence" \
    --check "bench/results/pool_math/$model"
done
```

Both straight-branch versions can be compared in one revision of the `797d898`. The `--check` command compares all individual measurements and final tables.

```sh
for layout in branch relative; do
  python3 scripts/library.py examples/libraries/PoolMath.hence "--$layout" \
    --output ".work/math-$layout" --controls
  python3 bench/pool_math.py ".work/math-$layout" \
    --check "bench/results/pool_math/$layout"
done
```

For the new package, use `python3 bench/pool_math.py .work/PoolMath --write .work/math-measured`.

## Built-in function and separate library

[Location stand](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/placement.py) creates three contracts in Anvil using ordinary transactions from a single sender with nonce 0, 1 and 2. The first is the PoolMath library. Two clients with the same ABI then provide a single `ratio(uint256,uint256)` method. The first computes the private itself, the second calls the library through `STATICCALL`.

[Full results](../placement.tsv) contains hashes of bytecodes and gas in groups. The minimum successful transaction is taken from seven pairs of arguments. The execution price includes the nested call when there is one.

| Option | Client code, byte. | Creation of a client | Success. | Dividing by zero | Error ABI or ETH | Minimum successful transaction |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Embedding | 42 | 62 391 | 88 | 80 | 80 | 21 420 |
| Separate library, cold address | 67 | 67 799 | 2 843 | 2 835 | 51 | 24 175 |
| Separate library, address in access list | 67 | 67 799 | 343 | 335 | 51 | 24 075 |

Deploying the library costs 77 095 gas, together with the client is 144 894. For a cold, successful call, 89 gas goes to preparation, 2 600 to access the address, 135 to run in the library, and 19 to return. The access list reduces the call price on 2 500 by adding 2 400 to the base transaction price. In this example, embedding is cheaper when creating and successfully calling, even with an already deployed library.

For each variant, the stand checks the 123 input with the exact gas limit and repeats them with a limit of one less. Bytes of response or revert, absence of logs, trace outcomes and gas are checked. The external client calls the library exactly once on each of 16's correctly encoded queries, including five with zero divisor. It only transmits the initial 68 bytes. The remaining 107 inputs are rejected before the library is called, including three valid `average`, `difference`, and `total` methods. For each of the three contracts, creation with non-zero ETH and insufficient gas is further verified in separate images.

After installing the tools from the section above, the build and verification are done from the root of the project.

```sh
python3 scripts/place.py examples/libraries/PoolMath.hence --method ratio \
  --at 0x5fbdb2315678afecb367f032d93f642f64180aa3 --output .work/Ratio
python3 bench/placement.py .work/Ratio --check bench/results/placement.tsv
```

## PoolMath deployment and Pricing deployment

[Pricing inspection](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/pricing.py) deploys a compact PoolMath and a client with a single `view` `ratio` method. This option checks the length of the library response and uses normal CREATE addresses with nonce 0 and 1. The total cost of deployment is 145 746 gas. You need a separate Pricing package to run.

```sh
python3 scripts/oracle.py examples/oracle/Pricing.hence \
  --library examples/libraries/PoolMath.hence \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --output .work/Pricing --controls
python3 bench/pricing.py .work/Pricing
```

The booth checks addresses from `plan.json`, code, ABI, returns and gas. In 24 transactions, the booth calls four library methods in order of announcement and in reverse order. For each of the client's 123 inputs, it checks execution with an exact gas limit and a unit limit below, first with a cold address, then with an access list. A successful response and a revert at dividing by zero are worth 2 858 and 2 850 of the cold address execution gas, respectively, or 358 and 350 when the library is included in the access list. In case of an ABI error or a non-zero ETH, the client consumes 51 gas and does not call the library.
