# The cost of Quota updates in Cancun

[Overview table](results/quota.tsv) shows the full gas cost from receipts. For each line, at least one compiler setting is taken. At least the group calculated **after summation within each assembly**. Column `candidate_minus_best` shows an excess over the best of the three competitors. A negative value means savings. [Second table](results/quota-frames.tsv) separates the execution within `DELEGATECALL` from the overhead. [Baseline data](results/quota-configs.json) contains all configurations, bytecode hashes, and prices for each call. Settings with the same bytes on all three addresses are combined.

## Reproduction

For a full run, you need Lean from `lean-toolchain` and local [toolkit](README.md#conditionalities) in `.work/bench`. Commands are executed from the root checkout. The full run retests [both Lean packages](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/quota.py), compiles competitors, deploys contracts to Anvil, and reconciles results files. With the `--write` flag, it replaces three files. A separate `--offline` check restores tables from JSON, checks source hashes, candidate images, creation prices and gas threshold formula. It does not repeat measurements or run Lean.

```sh
python3 bench/quota.py
python3 bench/quota.py --offline
```

Used Anvil 1.4.4, solc 0.9.0 with legacy and viaIR without CBOR, Solar 0.3.1 with gas and size. Running values are 1, 200, 10000 and 1000000. Both Cancun compilers have a target. Lithe 0.7.0 is compiled for Prague. The measured paths are executed on the same Cancun. [Full versions and SHA-256 tools](toolchain.py) is checked before measurements.

## Limits of comparison

* All builds start with a single snapshot. Each actually creates two implementations and the same [proxy](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Upgrade/build.py) with three transactions with nonce 0, 1 and 2. The cost of creation takes into account the initialization of the storage also at the addresses of the implementations themselves. Each subsequent call goes through a proxy. Gas includes calldata, route reading, delegated call and return. No access lists.
* `spending` has 28 transactions. The administrator sets limits for two users and transfers V1 to V2 via `upgrade()`. `reporting` has 32 transactions. The second implementation further supports the transition to V3 via `rebase()`. It sets the 160 bit of the admin word and allows you to read the amounts already written off in thousands of fractions. Changes are verified on previously filled accounts, including the limit of 10²⁴.
* Solidity uses the exact slots `2 + 2a` and `3 + 2a` [first](QuotaFirst.sol), [second](QuotaSecond.sol) and [extended](QuotaReporting.sol) implementations for the `a` address. In Lithe [first](QuotaFirst.lithe), [second](QuotaSecond.lithe) and [extended](QuotaReporting.lithe) contracts store accounts in built-in `map` with Bases 2 and 3. In Lithe, the name `upgrade` is reserved. Instead, `advance()` is called, and both selectors have four non-zero bytes. These options cannot be mixed in one migration. Comparison checks observed behavior on given histories. Formal proof is generalized only for a candidate within his [specification](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Upgrade/Template.lean).
* [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/quota.py) computes the expected responses and state on integer Python. After each transaction, all six affected slots are checked for each of the three addresses, response, status, revert data, no logs, and the exact route of the single nested call. Individual samples without counting in amounts check STATICCALL, excess tail, ETH, all truncations to the minimum length, zero selector and higher bits of the address.
* For each successful call of a candidate in the same initial state, two values of the gas limit are checked. On `candidate_minimum_gas`, the call passes, one below reverts. The threshold takes into account the 63/64 rule and the requirement to have more than 2300 units before SSTORE, including when writing the previous value. This may be higher than the actual cost of the receipt.
