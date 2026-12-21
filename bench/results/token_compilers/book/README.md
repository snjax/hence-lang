# Token.hence on Cancun

The input is [Token.hence](../../../../examples/fixed/Token.hence) at `226b3cfb`. The two verified images differ only in the build forecast. The forecast is absent during verification. Each column below prices one unchanged deployment and 47 calls. The positive history changes the seven zero transfer amounts to one, keeping approval amounts unchanged. This changes some outcomes. Compare gas **within** a history.

| History | Hence forecast | Runtime bytes | Deploy | Successful calls | Reverted calls | Calls | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| Strict | None | 427 | 190,526 | 1,179,257 | 279,006 | 1,458,263 | 1,648,789 |
| Strict | Strict | 438 | 192,904 | 1,138,945 | 279,160 | 1,418,105 | 1,611,009 |
| Positive | None | 427 | 190,526 | 1,158,317 | 317,406 | 1,475,723 | 1,666,249 |
| Positive | Strict | 438 | 192,904 | 1,158,744 | 317,588 | 1,476,332 | 1,669,236 |

The positive forecast reproduced the default package byte for byte for both creation and runtime. The strict forecast is an in-sample optimization. The positive history is a sensitivity test. Neither is evidence of a universal ranking. The exact constructor takes one uint256. Two untimed constructor probes use exact arguments for Hence and permit suffixes for the archived references. The measured deployments have identical arguments. The runner checks ABI, receipts, logs, state observations and the history digest before reporting costs.

| History | Compiler | Lowest deploy | Lowest calls | Lowest combined |
|---|---|---:|---:|---:|
| Strict | solc | 252,054 v19 | 1,427,344 v57 | 1,704,823 v48 |
| Strict | Solar | 193,301 v21 | 1,418,290 v56 | 1,619,267 v50 |
| Strict | Lithe | 202,768 v09 | 1,420,916 v37 | 1,629,734 v37 |
| Positive | solc | 252,054 v19 | 1,484,980 v27 | 1,739,034 v19 |
| Positive | Solar | 193,301 v21 | 1,475,808 v56 | 1,670,892 v21 |
| Positive | Lithe | 202,768 v09 | 1,479,095 v37 | 1,683,120 v09 |

Each minimum is taken over the [pinned settings](../strict/settings.tsv) independently. Each total uses a single image. [Default](default.json) and [guided](guided.json) include hashes and differences from each competitor. The default saves 85 gas against Solar on positive calls and loses 39,973 on strict calls. The strict forecast saves 185 gas on strict calls and loses 524 on positive calls. Neither image wins both histories on call gas alone. The proof policy uses Lean native evaluation. Exact allowance behavior assumes separation of the storage keys in the history's scope, and coverage of every accessed pair by that scope.

## Reproduce from the checkout

Install the [pinned tools](../../../toolchain.py) with `python3 bench/toolchain.py`. Run the following from the repository root. The first comparison recompiles all 57 reference images and checks their hashes and gas rows on both histories. The second uses the archived receipts.

```sh
set -eu
src=examples/fixed/Token.hence
out=$(mktemp -d)
data=bench/results/token_compilers
python3 -B scripts/hence.py build "$src" "$out/guided" --trust native --call-history "$data/strict/requests.json"
python3 -B scripts/hence.py build "$src" "$out/default" --trust native
python3 -B scripts/hence.py build "$src" "$out/positive" --trust native --call-history "$data/mixed/positive.json"
for image in creation runtime; do cmp "$out/positive/$image.hex" "$out/default/$image.hex"; done
python3 -B bench/token_book.py "$out/guided" --references > "$out/guided.json"
python3 -B bench/token_book.py "$out/default" > "$out/default.json"
for mode in guided default; do
  cmp "$out/$mode.json" "$data/book/$mode.json"
  python3 -B scripts/hence.py prove "$src" --conserves-supply --package "$out/$mode" --trust native --out "$out/$mode.lean"
done
```
