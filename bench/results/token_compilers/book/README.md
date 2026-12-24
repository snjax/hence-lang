# Token.hence on Cancun

The compiler built [Token.hence](../../../../examples/fixed/Token.hence) four times. The automatic build and the build guided by the strict history produced identical creation and runtime bytes. Deployment pricing alone and the positive forecast produced a second, smaller image. Verification used the source and package alone.

Each row measures a single deployment and 47 calls. The positive history changes the seven zero transfer amounts to one, keeping approvals unchanged. This changes some outcomes. Compare gas **within** a history.

| History | Hence build | Runtime bytes | Deploy | Successful calls | Reverted calls | Calls | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| Strict | Default | 433 | 191,822 | 1,136,891 | 279,104 | 1,415,995 | 1,607,817 |
| Strict | Deployment only | 426 | 190,310 | 1,179,197 | 279,006 | 1,458,203 | 1,648,513 |
| Positive | Default | 433 | 191,822 | 1,156,815 | 317,532 | 1,474,347 | 1,666,169 |
| Positive | Deployment only | 426 | 190,310 | 1,158,263 | 317,406 | 1,475,669 | 1,665,979 |

The automatic build [estimates the cost of a first call](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/fixed.md#optimizing-for-a-workload) without reading either history. A fast path skips redundant writes on zero transfers. The overflow check on a credit reuses the amount kept for the event. It tests the destination balance after the debit, including when both addresses coincide. Both ordinary debit paths share a static failure check on rejection, while successful transfers enforce the static restriction at their first effect.

The direct transfer now branches on the amount itself. Compared with the 434-byte build at `140535ca`, this saves 14 gas on a positive direct transfer and costs 8 gas more on a zero direct transfer. The strict history has 10 positive and 3 zero direct transfers, saving 116 gas across the calls. The positive history saves 182 gas. Both histories were available during development. Other workloads can change the ranking.

The exact constructor takes one uint256. Two untimed constructor probes use exact arguments for Hence and permit suffixes for the archived references. The measured deployments have identical arguments. The runner checks ABI, receipts, logs, state observations and the history digest before reporting costs.

| History | Compiler | Lowest deploy | Lowest calls | Lowest combined |
|---|---|---:|---:|---:|
| Strict | solc | 252,054 v19 | 1,427,344 v57 | 1,704,823 v48 |
| Strict | Solar | 193,301 v21 | 1,418,290 v56 | 1,619,267 v50 |
| Strict | Lithe | 202,768 v09 | 1,420,916 v37 | 1,629,734 v37 |
| Positive | solc | 252,054 v19 | 1,484,980 v27 | 1,739,034 v19 |
| Positive | Solar | 193,301 v21 | 1,475,808 v56 | 1,670,892 v21 |
| Positive | Lithe | 202,768 v09 | 1,479,095 v37 | 1,683,120 v09 |

Each minimum is taken over the [pinned settings](../strict/settings.tsv) independently. Each total uses a single image. The default saves 1,479 gas on deployment against Solar, 2,295 and 1,461 on calls alone, and 11,450 and 4,723 on the combined costs for strict and positive respectively. On the positive history, deployment pricing beats the default by 190 gas overall.

The [default](default.json), [strict forecast](guided.json) and [deployment only](deploy.json) records include hashes and differences from each competitor. Proofs use Lean native evaluation. Exact allowance behavior assumes separation of the storage keys in the history's scope and coverage of every accessed pair by that scope. The separate stored-supply proof does not require those two assumptions.

## Alpha.2 baseline

The [alpha.2 gas guide](https://github.com/snjax/hence-lang/blob/b02b721f89c32cc1ba2291694c73dd9f36c05df0/docs/gas.md#L102) selected `v00` for Strict. We reconstructed the [creation](../alpha/creation.hex) and [runtime](../alpha/runtime.hex) bytes with the Fixed backend for Token.lean, 100 expected calls and constructor suffixes allowed. The SHA-256 of each decoded byte string matches [the tagged inputs](../strict/inputs.json). This procedure compares measured images without relying on the current compiler to keep generating the alpha layout.

Run `python3 -B bench/beta_performance.py --alpha-token .work/alpha-token` after installing the tools to replay these bytes on both frozen histories with Anvil and Lean. The runner compares all Strict receipts with the original `v00` column and all Positive receipts with the [new measurements](../alpha/positive.tsv). Alpha.2 reported different profiles on Positive. The baseline keeps the Strict image fixed.

## Reproduce from the checkout

Install the [pinned tools](../../../toolchain.py) with `python3 bench/toolchain.py`. Run the following from the repository root. The first comparison recompiles all 57 reference images and checks their hashes and gas rows on both histories. Subsequent comparisons use the archived receipts.

`--lean` also replays Default and every reference in [ProjectReplay](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/IR/Auto/Batch/ProjectReplay.lean). Each history has a separate Lean proof and native trust report. The proof checks the creation and runtime bytes, every transaction's result, logs, child calls and gas, then compares deployment and call totals. The [Default receipts](receipts.tsv) include both deployments and all 94 calls. See [gas targets](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/gas.md#independent-gas-targets) for the model limits and pool comparison.

```sh
set -eu
src=examples/fixed/Token.hence
out=$(mktemp -d)
data=bench/results/token_compilers
python3 -B scripts/hence_alpha.py build "$src" "$out/default" --trust native
python3 -B scripts/hence_alpha.py build "$src" "$out/deploy" --trust native --expected-calls 0
python3 -B scripts/hence_alpha.py build "$src" "$out/guided" --trust native --call-history "$data/strict/requests.json"
python3 -B scripts/hence_alpha.py build "$src" "$out/positive" --trust native --call-history "$data/mixed/positive.json"
for image in creation runtime; do
  cmp "$out/guided/$image.hex" "$out/default/$image.hex"
  cmp "$out/positive/$image.hex" "$out/deploy/$image.hex"
done
python3 -B bench/token_book.py "$out/default" --lean "$out/replay" > "$out/default.json"
cmp "$out/replay/receipts.tsv" "$data/book/receipts.tsv"
python3 -B bench/token_book.py "$out/guided" > "$out/guided.json"
python3 -B bench/token_book.py "$out/deploy" > "$out/deploy.json"
for mode in default guided deploy; do
  cmp "$out/$mode.json" "$data/book/$mode.json"
done
for mode in default deploy; do
  python3 -B scripts/hence_alpha.py prove "$src" --conserves-supply --package "$out/$mode" --trust native --out "$out/$mode.lean"
done
```
