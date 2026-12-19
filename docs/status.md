# Alpha coverage and gas costs

Use this alpha to develop and verify contracts locally. The verifier models a [subset of Cancun](../Hence/EVM) and [nested calls](../Hence/World). Each profile restricts the supported programs, states and environments. Contracts handling real assets require a separate audit.

## Verify a contract

Install Python 3.11 or later and the [pinned Lean toolchain](../lean-toolchain). Choose a fresh output path and run the following commands from the project root.

```sh
python3 scripts/hence.py build examples/auto/Claim.hence .work/Claim --engine auto
python3 scripts/hence.py verify examples/auto/Claim.hence .work/Claim --engine auto
```

[Claim](../examples/auto/Claim.hence) demonstrates an event, a conditional debit and a typed error. Give `verify` the approved source independently of the package. The certificate binds that source to specific creation and runtime bytes. Check [economic properties](../scripts/hence.md#model-property) separately. Bytecode can faithfully implement an unsafe specification.

Lean checks the proof. The [trust mode](../scripts/hence.md#solver-trust) determines whether verification may use native evaluation, Z3 or cvc5. Inspect `trust.json` when present, along with the theorem premises.

## Coverage

* **Fixed** covers [Token](../examples/fixed/Token.lean) and [SharePool](../examples/fixed/SharePool.lean). The checks for 13 SharePool methods cover direct calls and histories assuming distinct allowance keys occupy distinct slots. [Rules](../examples/fixed/SharePool.rules) specify pricing and rounding. A check on a [fixed key set](../examples/fixed/SharePool.scope.json) leaves collisions outside that set open. [Isolation](../Hence/IR/Auto/Batch/Isolation.lean) covers reentrant calls to the pool, including reads during updates.
* **External code** supports three levels for [external reads](../scripts/hence.md#external-reads). Use an ABI alone, an explicit behavioral assumption or verified code. A signature alone gives no guarantee about the value returned. The project supports [inline and external libraries](../examples/libraries/README.md) and [upgrade checks for state, behavior and proxies](../scripts/hence.md#upgrades-without-data-migration). Arbitrary migrations between storage layouts remain outside this guarantee.
* **Uniswap V1** has a [specialized Exchange profile](../examples/historical/Exchange.md) for 34 named methods and ETH reception. The [historical comparison](../bench/results/v1-market/README.md) checks specific calls and documents differences in decoding.
* **Curve 3pool** has a [specialized profile](../examples/historical/ThreePool.md) covering 38 pool methods. The [network proof](../Hence/ThreePool/Linked.lean) links the pool, LP token and three token instances under assumptions about addresses, state and installed code. Coverage of nested calls from the pool does not extend automatically to direct calls to LP `set_name`. A [separate test](../scripts/test_three_pool_queries.py) checks specific query sequences.

These certificates cover the generated code. Full equivalence with historical deployments remains open. Receipt comparisons cover the sequences tested.

## Gas on Anvil Cancun

Each total includes deployment and all calls in the workload, including reverts. Parent transactions include the gas spent on nested calls. Each competing compiler gets its best measured total from a single build for that workload.

| Workload | Fixed | Solar | solc | Lithe |
|---|---:|---:|---:|---:|
| [Token v00, 47 calls](../bench/results/token_compilers/README.md) | 1 669 839 | 1 619 267 | 1 704 823 | 1 629 734 |
| [SharePool, 57 calls](../bench/results/share_pool_compilers/README.md) | 2 806 575 | 2 822 235 | 2 973 469 | 3 001 463 |
| [PoolLeanOps, pool and two tokens, 62 calls](../bench/results/project_pool/holdout/README.md) | 3 929 322 | 3 962 461 | 4 257 161 | 4 175 801 |

On the holdout workload, PoolLeanOps saves 33,139 gas overall compared with `solar-deploy`. It costs more than `solar-calls` on 31 of 62 calls. The [settings](../bench/results/project_pool/holdout/settings.tsv) were fixed before the run. Results depend on the [workload forecast](../bench/results/share_pool_compilers/profiles/README.md), compiler versions and options. Follow the links in the table for reproduction commands.
