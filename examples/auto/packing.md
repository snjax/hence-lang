# Two bounded fields in one EVM slot

With `--pack`, the `auto` engine looks for pairs of scalar `UInt` fields that fit in one storage word. For each field, the compiler extracts boundaries from explicit invariants of the form `x <= limit`, `x < limit`, `threshold <= x`, `threshold < x`, or equality with a number. The lower limit is zero by default. Packaging requires finite upper bounds and a constructor with fixed initial values. If there is no suitable pair, the build with this option will end with a diagnosis.

In [Rate](curves/Rate.hence), the invariants determine `rate = budget / units` with integer division. The compiler stores only `budget` and `units`, both bounded by `2^112 - 1`. `units` starts at one and stays positive.

```sh
hence build examples/auto/curves/Rate.hence .work/PackedRate --engine auto --pack
hence verify examples/auto/curves/Rate.hence .work/PackedRate --engine alpha
```

`plan.json` specifies physical slots and a decoding scheme.

```json
{
  "slots": {"budget": 0},
  "packing": [{"low": "budget", "high": "units", "bits": 112, "bias": 1}]
}
```

For the word `w` in slot 0, the logical values are equal to `budget = w % 2^112` and `units = w / 2^112 + 1` with integer division. At launch, `budget = 0` and `units = 1` correspond to zero word. With the successful addition of `amount` and `count`, the compiler can write one `w + amount + count * 2^112` number. The Lean check associates this transition with the instructions of the final bytecode, including extracting fields using shifts and masks. The effect is tested for each field. If an action allows transfer from junior to senior in violation of the specification, it will not receive a certificate.

## Choosing the actual gas cost

With the `--auto-pack` flag, the compiler compares the usual placement with a maximum of five packaging options. For each, he goes through the same options of the dispatcher. First, the `--pack` circuit is checked, then the individual pairs, including permutations and offsets, are checked. Previously, fields are considered that are more often found in one method, taking into account the profile weights. In the absence of suitable boundaries or the constructor with arguments, the usual scheme remains. Without the `--pack` and `--auto-pack`, the new build from scratch retains individual slots.

To measure, you need a fixed Anvil from `python3 bench/toolchain.py`.

```sh
hence build examples/auto/curves/Rate.hence .work/ChosenRate --engine auto --auto-pack
hence verify examples/auto/curves/Rate.hence .work/ChosenRate --engine auto --auto-pack
python3 scripts/test_auto_select.py --linked
```

Without `--workload`, the profile includes one deployment and calls in order ABI. Methods without arguments are invoked once, the rest twice, with all arguments first 0, then 1. For `bool`, it is `false` and `true`, for addresses 0 and 1. The constructor's argument is 1. The weight of each transaction is equal to one. If such a scenario does not cover the normal operation of the contract, add to both `--workload file.json` commands. Weights change the estimate of cost, each call is executed once.

Each Anvil Cancun candidate is matched with transaction outcomes, responses, logs, contract balances, and decoded field values after each step. The `.work/ChosenRate.gas.json` report lists candidates, schemas, profiles, and the actual `gasUsed`. The winner is the minimum weighted amount, taking into account the failures, then the smaller runtime size and the order of the offer. For example, for Rate on a standard profile, the cost of the original variant was 197 095 gas, selected 166 318, including deployment. The search is limited to the number of candidates and the given calls.

The final bytes are subject to the usual Lean independent verification. The builder publishes the package only after its success. The `verify --auto-pack` command also reproduces the selection and compares the report. When updating, fix the layout via `--layout-from`, even if the first package is received from `--auto-pack`. Changing the frequency of reading can change the winner.

The table shows [test results](../../scripts/test_auto_select.py). Each cell contains a minimum weighted cost among dispatchers for this group of layouts.

| Source and profile | Separate slots | First couple. | Best packaging. |
|---|---:|---:|---:|
| Measurements, standard | 210 918 | 187 943 | 187 943 |
| Measurements: One record and two reads with 5000 weight | 232 473 170 | 232 507 372 | 232 507 372 |
| Sensor, three fields, standard | 260 605 | 247 905 | 235 746 |
| Measurements, range limits and three failures | 202 975 | 182 183 | 182 183 |

## Update

`--layout-from` fixes the numbers of occupied slots, pair composition, bit size and offset. Fields can be reordered. If the boundaries of the new version go beyond the available range, the build stops. Changing the boundary within the range still requires proof of state compatibility. For the new version, specify only `--layout-from .work/PackedRate`. It is impossible to search for pairs again with a compatible update.

```sh
hence build RateV2.hence .work/PackedRateV2 --layout-from .work/PackedRate --engine alpha
hence upgrade examples/auto/curves/Rate.hence .work/PackedRate RateV2.hence .work/PackedRateV2
```

By default, `upgrade` checks that the same storage words work for both versions. To change the packing, build both layouts independently and [prove a snapshot migration](../../scripts/hence.md#migrating-an-auto-storage-layout) with `--migrate-layout`. The proof covers the transformation on every admissible old state. Add [`--migration-code FILE.hex`](../../scripts/hence.md#compiling-a-migration-runtime) to certify and emit the exact runtime for the storage owner's frame. The bytes are unguarded. Never expose them as a public method. The surrounding upgrade protocol must enforce authorization, one-time execution and an atomic implementation switch.

A full example of a field-shifting and slot-addition update generates `python3 scripts/test_auto_packing.py --linked --gas`. The `--gas` flag will need Anvil from `python3 bench/toolchain.py`. The [Table of comparisons](../../bench/results/auto_affine/README.md) includes both a conventional Rate build and a packed variant.
