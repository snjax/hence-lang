# Binary division and bounded arguments in the public auto compiler

The three programs under [bench/auto_samples](../../auto_samples) use the
same source language and command as user projects. No method-specific Lean
proof or layout hint is supplied. From the repository root on x86-64 Linux,
with the project's Lean toolchain installed, run

```sh
python3 bench/toolchain.py
python3 scripts/test_auto_binary.py
python3 scripts/test_auto_uniform.py
python3 scripts/test_auto_compact.py
python3 scripts/test_auto_precheck.py
python3 bench/auto_samples.py --check
```

The first command installs digest-pinned tools under `.work/bench`. The
second verifies mixed unsigned bounds and a strict capacity constraint,
including a missing prior bound and the boundaries at 255 and 256 bits.
It changes a quotient shift from 72 to 71 and a capacity limit from 255 to
254 bits in separate tests. Each mutation updates both runtime and
initcode and must fail in Lean. The third checks common
calldata gates and shared operands. It alters the width threshold, the
argument position and the constant in fresh delivery proofs. It also
swaps selector shifts on three dispatcher layouts and requires Lean to
reject each mutation. The fourth tests the compact dispatcher over
several table sizes and selector distributions. The fifth reverses
the success and rejection weights on two more contracts with one and
two arguments. It checks identical outputs for the same transactions,
checks the selected layout in each profile and requires Lean to reject
a shortened calldata threshold. It also increases the frequency of one
method sixteenfold and checks that keeping the original order costs less.
The benchmark runs
`scripts/hence_alpha.py build SOURCE DIRECTORY --engine auto` for each contract
with default trust. Use `--packages DIR` to run the independent
`hence.py verify` on previously built `DIR/<contract>` packages instead.
Use `--write` in place of `--check` to refresh all three result files.

## Effect of the compiler change

The baseline is commit `89c6e41`. Its benchmark uses the same inputs and
reference compilers. To replay it in isolation, run
`git worktree add --detach ../hence-baseline 89c6e41` and run the first
and last commands there. The baseline retains the full JSON and summary.

| Contract | Runtime bytes | Deployment gas | Successful calls, sum | Reverted calls, sum |
|---|---:|---:|---:|---:|
| FractionalMeter | 110 → 73 | 76,839 → 69,031 | 166,484 → 166,382 | 198,803 → 198,731 |
| ParcelIndex | 116 → 77 | 78,077 → 69,895 | 257,116 → 257,040 | 170,990 → 171,076 |
| SpotValue | 83 → 52 | 70,855 → 64,489 | 108,053 → 107,998 | 150,998 → 150,980 |

A quotient by a binary constant can use a short shift even when no
remainder is requested. The scheduler also tries two upper-bound checks
as shifts followed by OR. Candidate selection compares both code length and
execution costs. Invariant matching folds constant expressions before
looking for redundant checks. Against the baseline, 19 successful calls
cost less and 4 cost more. Of the 24 rejected calls, 12 cost less, 4
the same and 8 more. All reference images and gas measurements stayed
unchanged.

### Combining a capacity check and a write

For an existing scalar `x` and argument `n`, a guard
`n <= 2^k - 1 - x` or `n < 2^k - x` followed by `x += n` can use
`(n | ((x + n) mod 2^256)) >> k == 0`. The high bits of `n` must be
tested even when the word addition wraps. The proof requires a prior
bound `x < 2^k` and `k < 256`. Two in-range inputs then sum to less
than `2^256`. The backend tries this for widths of at least 48 bits to
save a long literal. It keeps the result on the stack for the store
and return, and disallows reloading an overwritten slot.

Between `91db64a` and `a4df489`, FractionalMeter dropped from 89 to 74
runtime bytes and from 72,489 to 69,247 deployment gas. Each of six
successful calls cost the same. The three rejected credits above the
limit each cost six more gas, three above Lithe and one above Solar.
The other six rejected calls and both other programs were unchanged.

### Rejecting invalid calls with a selector shift

For compact dispatch the compiler can shift the four-byte selector by
the rejection flag, which is the call value, optionally combined with
a short-calldata flag. Zero leaves the selector unchanged. When every
ABI selector is odd, any nonzero left shift produces an even word.
When every selector has bit 31 set, any nonzero right shift clears it.
Lean checks the selected opcode and the corresponding property of every
tag against the final image. Other masked tables keep `ISZERO MUL` and
reserve tag zero for invalid requests.

Compared with `a4df489` the single shift saves one byte, 216 deployment
gas and five gas on each of the 15 calls to FractionalMeter. This brings
the rejected credits two gas below Lithe's best result. Both other
programs and all reference images and receipts are unchanged.

### Deploy versus repeated calls

The following table isolates routing changes using ParcelIndex.

| Version | Runtime bytes | Deploy | 12 successful calls | 8 reverts | One deployment + one run |
|---|---:|---:|---:|---:|---:|
| Binary quotients, 3832bda | 95 | 73,785 | 257,100 | 170,990 | 501,875 |
| Common gate, cada311 | 81 | 70,759 | 257,020 | 171,028 | 498,807 |
| Common gate with preload, e5719e1 | 77 | 69,895 | 257,068 | 171,100 | 498,063 |
| Drop selector, dc31732 | 77 | 69,895 | 257,060 | 171,100 | 498,055 |
| Early rejection via `--workload`, 5ef2df0 | 78 | 70,111 | 257,120 | 170,559 | 497,790 |
| Balanced selector order (default) | 77 | 69,895 | 257,040 | 171,076 | 498,011 |
| Balanced early rejection via `--workload` | 78 | 70,111 | 257,100 | 170,556 | 497,767 |
| Solar gas, runs 1 | 79 | 70,391 | 257,252 | 170,561 | 498,204 |

The shared length and nonpayable check maps bad calls to the absent
selector zero. This requires a common positive ABI arity and nonzero
selectors. The new pass can lift one common unsigned argument, optionally
with a one-byte literal, before this gate. It accepts straight-line method
bodies with matching loads. Lean checks the final instruction prefix, the
selector comparisons, the stack delivered to each arm and each result.
For a nonterminal arm that starts with the common load, a single POP
replaces three bytes. After the comparison, discarding the selector exposes the
argument below it and costs one gas less than DUP2.

### Balancing equally frequent calls

For distinct straight-line scalar returns that share a calldata load, the
compiler minimizes the maximum successful call cost subject to no increase
in their sum. It compares equal arguments, accounting for the intrinsic
cost of the selector bytes. A final XOR consumes the selector and avoids
the JUMPDEST. A one-byte literal specific to that method can move into a
different branch with PUSH1 DUP3, reading the common word below the
selector. This keeps the size and count of zero bytes unchanged. The
original order wins ties if already optimal. Among equally good
improvements, the lowest selector sequence wins. The existing Lean checker
verifies each body against the actual stack and its corresponding DSL method.

Relative to dc31732, `batch` costs 25 less, `page` costs 15 less and
`district` costs 35 more per successful call. Every rejection costs
three less. The most expensive successful transaction fell from 21,717
to 21,715. Compared with the common gate alone, preload saves 864 gas
at deployment and costs 68 extra per complete run. Keeping the 81-byte
version becomes cheaper on the thirteenth run of this stateless workload.
It remains available with `--router grouped`.

With explicit `--workload`, the optimizer also measures the original order
and can reject short or paid calls before reading the shared argument and
selector. On these 20 transactions, early rejection saves 75 gas on each
of seven rejections. It adds five gas to each of 12 successful calls and
to the full-size unknown selector, plus 216 at deployment. For this
contract the branch pays for itself with at least four short or paid calls
out of 20.

The optimizer priced eleven distinct images on the same inputs and picked
the 78-byte image for 497,767 gas at weight 1. At weight 8 it picked
the same image for 3,491,359 gas versus 3,494,823 for the default.
To reproduce the second choice, run the following after the toolchain
setup. Change `weight` to 1 for the single-run profile.

```sh
python3 - <<'PYTHON'
import json
from pathlib import Path

casefile = Path("bench/results/auto_samples/measurements.json")
data = json.loads(casefile.read_text())["contracts"]["ParcelIndex"]
calls = [dict(name=name, input=tx["input"], value=tx["value"], sender=i%2,
              expect="success" if tx["status"] else "revert",
              output=tx["output"], weight=8)
         for i, (name, tx) in enumerate(data["cases"].items())]
Path(".work/parcel.json").write_text(json.dumps(dict(
    version=1, calls=calls, source_sha256=data["source_sha256"]["hence"])))
PYTHON
python3 scripts/hence_alpha.py build bench/auto_samples/ParcelIndex.hence .work/parcel \
    --engine auto --workload .work/parcel.json
python3 scripts/hence_alpha.py verify bench/auto_samples/ParcelIndex.hence .work/parcel \
    --engine auto --workload .work/parcel.json
```

## How to read the comparison

Each count shows transactions where auto used strictly less gas than
every setting of the specified compiler. Constructor rejections are
recorded separately.

| Compiler | Deployments | Successful calls | Reverted calls |
|---|---:|---:|---:|
| solc | 3/3 | 23/23 | 14/24 |
| Solar | 3/3 | 19/23 | 14/24 |
| Lithe | 3/3 | 19/23 | 14/24 |

* [summary.tsv](summary.tsv) picks the single image per family minimizing
  one successful deployment plus all calls in order. Each transaction uses
  receipt gas including intrinsic gas. Deployment with 1 wei, static probes
  and cross-checks of committed views are excluded from these totals.
* [calls.tsv](calls.tsv) gives each reference family its own minimum per
  transaction, potentially combining different settings. Positive
  `auto_minus_best` means auto costs more. Auto beat the best of the 17
  on 19 of 23 successful calls and 10 of 24 rejected calls. The four
  successful exceptions were `ParcelIndex.district`, where Solar used 10
  and Lithe used 24 less gas per call. Among single reference images,
  the cheapest sums for success were 166,478, 257,144 and 108,103 gas in the
  contract order above. Auto reduced deployment gas by 928, 496 and
  1,360 against the cheapest deployment per contract in the same order.
* [measurements.json](measurements.json) includes source and bytecode hashes,
  every compiler label, input, expected output and post-state, individual gas
  and the separately measured constructor rejection. Identical images share
  a replay after checking each ABI, mutability and selector map.

All 17 references use the pinned [toolchain](../../toolchain.py). Solc
0.9.0 uses legacy and via-IR, Solar 0.3.1 uses gas and size, each for
1, 200, 10,000 and 1,000,000 runs. Lithe 0.7.0 targets Prague. Every image
executes under Cancun on Anvil 1.4.4. Solidity and Lithe use explicit shifts
and the same bounded, unchecked operations where the input guards or
reachable storage imply word safety. ParcelIndex also exercises ordinary
division by 100.

The harness deploys real initcode, checks the returned runtime, alternates
two callers and compares raw receipts and traces with an independent
integer model. Checks include trailing data, short and unknown calls,
empty calldata, nonzero value, range boundaries, balance, the declared
storage slot, view results and absence of events or nested calls. An
ephemeral caller in a separate trace simulates STATICCALL for each zero-value
case. It does not change the benchmark deployment. These finite histories
compare the reference implementations on the selected workload. Only the
auto images are certified against their DSL sources.
