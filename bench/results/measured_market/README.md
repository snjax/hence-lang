# MeasuredMarket on Cancun

This historical A/B isolates body sharing with the earlier checkedMax
source. The [current compiler comparison](../measured_compilers/README.md)
uses the capped invariant and two additional arithmetic optimizations.

Sharing the two directions of the swap saves **58,576 gas on deployment**
and **1,769 on ten calls**. A successful `sellX` costs 274 less and a
successful `sellY` costs 297 less. The empty-reserve refusal costs 18 more
because the entry path supplies the token slots before the first read.

| Fixed compiler | Init bytes | Runtime bytes | Deploy | 4 successes | 6 reverts | 10 calls | Deploy + calls |
|---|---:|---:|---:|---:|---:|---:|---:|
| Separate bodies | 690 | 628 | 234,833 | 242,124 | 233,209 | 475,333 | 710,166 |
| Shared body | 419 | 357 | 176,257 | 240,982 | 232,582 | 473,564 | 649,821 |

[Transaction receipts](gas.tsv) follow the order of the
[shared test driver](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/test_fixed_measured_market.py). The
`internal-selector` row attempts to call the private transition through
the external ABI. Negative differences indicate savings.

## Conditions

The two builds use the same [source](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MeasuredMarket.lean),
ABI, default dispatch policy and transient lock. On a complete swap, both
perform three `STATICCALL` balance reads and two strict ERC-20 calls in the
same order. The shared body keeps each loaded target address on the stack,
reducing token-slot loads from five to two. The compiler checks the two
entry paths against their respective operation sequences.

The benchmark launches a fresh pinned Anvil 1.4.4 on Cancun per build.
Two real ERC-20 deployments precede the market deployment. Initial reserves
are 1,000 and 2,000, and approvals are 500 per token after the first two
reverted calls. The driver checks exact child calldata, return values, logs,
reserves and allowances, including rollback after debits. It independently
searches for the maximum payout. The runner compares transaction inputs,
addresses, statuses and logs across both runs, excluding the changed market
initcode from input equality. Gas is mined receipt gas including calldata
and refunds. Token deployments, funding and approvals are checked for equal
gas and excluded from the totals. Init sizes exclude the 64 constructor
argument bytes, which are charged on deployment.

Each run rechecks both packages with `hence.py verify --engine fixed --trust native`.
The checked claim is `Hence.Request.delivered`, with six native evaluation
obligations per build. These are ABI-only certificates requiring
`Coverage.SupportedSeries` for external execution. The concrete ERC-20
history is a differential test. The measured savings apply to these ten calls.
[Inputs](inputs.json) record the hashes, trust counts, ABI and peer assumptions.

## Reproduction

Run the benchmark in the pinned checkout below. This matters because
verification compares the original contract declaration with the local
source, which has since changed. The two compiler revisions used for the
A/B differ in two compiler modules and a regression test.

```sh
export LEAN_NUM_THREADS=2
git worktree add --detach ../measured-sharing 6baf43552eaf8f1ddfceaf1af0c2f15f8a8b9169
cd ../measured-sharing
python3 bench/toolchain.py
mkdir -p .work
git worktree add --detach .work/mm-before 98addc8aa4837aa487fb1ce6b09d0e6fa3f9e4fb
git worktree add --detach .work/mm-after d5c2fb13a55c81730a0b1955940204e800fd7695
for build in mm-before mm-after; do
  (cd ".work/$build" && python3 scripts/hence_alpha.py build examples/fixed/MeasuredMarket.lean \
    .work/market --engine fixed --trust native) || exit 1
done
python3 bench/measured_market.py --check .work/mm-before/.work/market .work/mm-after/.work/market
```

Run the same command with `--write` to regenerate the tables.
