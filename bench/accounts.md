# Address storage on Cancun

The four contracts from [examples/accounts](../examples/accounts) provide the same `read(address)` and `update(uint256)`. The update reads and changes the cell of the immediate caller. At the beginning, all the cells are zero.

| Contract | A new value for the former x | When an Explicit Verification Rejects an Update |
| --- | --- | --- |
| SampleAccount | ⌊(x + y)/2⌋ | No need to check. |
| CheckedAccount | x + y | When overflowing before recording |
| SumAccount | x + y | Verification of conceivability in the output of the result adds the compiler |
| MixedAccount | y + ⌊x/y⌋ | Before reading at y = 0, when giving the result in case of overflow |

When overflowing, the result of the usual call at CheckedAccount and SumAccount is the same, the state is maintained. In a static context, the CheckedAccount has time to fail with empty data. In SumAccount, the write attempt causes an exception and consumes the entire budget of the child call.

## How to Repeat Measurements

Use the [historical checkout](README.md#reproduce-the-historical-inputs) for the recorded `Nat` sources. From its root, regenerate the account packages and compare the saved measurements offline.

```sh
for file in examples/accounts/*.hence
do
    python3 -B scripts/cell.py "$file"
done
python3 -B bench/accounts.py --offline --require-win
```

The check compares the package bytes, recalculates the candidate costs and rebuilds the table. With the historical research archive, add `--artifacts artifacts` to check its manifest. The [alpha.3 archive](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/alpha.md) has a different set of reference contracts.

To measure every implementation again, keep the generated packages and run the following commands with the pinned Anvil and compiler versions.

```sh
python3 bench/toolchain.py
python3 bench/accounts.py --check --require-win
```

Use `--candidate-only` to run only the Hence contracts on Anvil. The `--write` flag replaces the recorded results and table. [verify_cell.py](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/verify_cell.py) checks Lean certificates independently.

## Methods

* Each contract and each different pair of creation and execution images follow the same sequence of 110 transactions from the four senders. Statuses, exact return data, absence of events and child calls, getter reads and for direct calculation of the values of the cells after each transaction are checked. Among the inputs are extra bytes, all lengths shorter than 36, non-zero payment, and addresses with non-zero senior bits.
* 12 calls are made through an intermediary. Only the intermediary code is set, the status of the target contract is always achieved by real calls. For each pair, STATICCALL is executed first, then CALL. The child call receives 100 000 units of gas. The scenario checks that the storage key is equal to the address of the intermediary.
* A separate fifth sender checks for our 44 images the budget pairs with cold and hot key. Check the minimum budget, failure when reduced by one, the cost of SSTORE, limiting the remaining gas before recording and return when cleaning the cell. These calls and calls from the intermediary are not included in the amount of gas for normal transactions.
* Each contract has an 33 comparison configuration. For solc and Solar, one Solidity pattern generates both a straight array of `uint256[1<<160]` and `mapping(address => uint256)`. The array places the value directly on the address number, as in our images. For Lithe, `map` is used. The target version of Lithe is Prague, all images are executed on Cancun. In both implementations of the comparison, the average is considered without overflowing with the bit formula. The divider is checked before reading the state.
* In [accounts.tsv](results/accounts.tsv), the cost of an ordinary call is taken from the transaction receipt, taking into account the input data and the return of gas. The column of the compiler shows the minimum amount of the group under one configuration, and the column of wins counts the strict wins against the minimum price of each particular transaction. All configurations and individual costs are saved in [accounts.json](results/accounts.json). For the same pairs of images, one line with several settings is used.
* The `--require-win` only checks for successful deployment, reading, and writing. In this set, all four deployments, 72 reads and 49 entries are cheaper. Of the 319 rejected transactions, 19 is cheaper. The biggest loss is 68 units of gas at non-zero pay on reading.

## Early denial at MixedAccount

[General theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Proof/Account/Early/Backend.lean) allows you to exclude reading storage with zero argument. To do this, the optimizer proves that it is this argument that fully defines the scope of arithmetic over `Nat`. Verification of the feasibility of the result in `uint256` is still performed at the end.

| Indicator | With an overall ABI inspection | With separate check (`--standard`) |
| --- | ---: | ---: |
| Runtime, byte | 82 | 86 |
| Deployment | 71 041 | 71 905 |
| Winning reading. | 19 | 19 |
| Winnings with a successful upgrade | 16 | 8 |
| Failure at zero divisor, frame gas | 77 | 81 |
| Failure on short argument `update`, frame gas | 77 | 68 |

The win is measured in gas relative to the best comparison configuration on the same call. Both options are tested on the Anvil. The results tables contain the default option. To repeat the measurements of the second option separately, replace the `MixedAccount` package in `.work` with the `python3 scripts/cell.py examples/accounts/MixedAccount.hence --standard --controls` command and run `python3 bench/accounts.py --require-win` without `--check`.
