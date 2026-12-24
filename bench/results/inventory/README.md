# Inventory measurements on Cancun

[Inventory](../../../examples/inventory/Inventory.hence) moves amounts in either direction between two fields. [Warehouse](../../../examples/inventory/Warehouse.hence) has three fields, three movement paths and three views. Both totals start at 100. Every nonzero movement is reachable and exercised in both examples.

## Recorded transactions

Each cell below gives the candidate value and the lowest reference value for the same row. Values use gas except for byte counts. The final column compares a single build over successful deployment and the entire call history. The best deployment, best call total and best combined result can come from different builds.

| Example and layout | Runtime bytes | Deploy | All calls | Deploy + calls |
|---|---:|---:|---:|---:|
| [Inventory, standard](base-Inventory.tsv) | 169 / 131 | 111828 / 103796 | 857230 / 856842 | 969058 / 960690 |
| [Inventory, sized](SizedInventory.tsv) | 129 / 131 | 103360 / 103796 | 856508 / 856842 | 959868 / 960690 |
| [Inventory, sized, store only `right`](OneInventory.tsv) | 116 / 119 | 78377 / 79029 | 815347 / 815529 | 893724 / 894762 |
| [Warehouse, standard](base-Warehouse.tsv) | 249 / 189 | 151276 / 138520 | 1216424 / 1215885 | 1367700 / 1355354 |
| [Warehouse, sized](SizedWarehouse.tsv) | 188 / 189 | 138300 / 138520 | 1215666 / 1215885 | 1353966 / 1355354 |
| [Warehouse, sized, derive `shelf`](DerivedWarehouse.tsv) | 173 / 182 | 112874 / 114810 | 1183207 / 1183447 | 1296081 / 1299162 |
| [Four, sized, derive `shelf`](Four.tsv) | 188 / 197 | 138300 / 140242 | 1237925 / 1238165 | 1376225 / 1379312 |
| [Solo, sized, derive `dock`](Solo.tsv) | 41 / 31 | 62195 / 60009 | 211859 / 211641 | 274054 / 271650 |

Both standard routers lose on deploy and on the entire history. The Inventory views save 10 to 11 gas per call. Warehouse saves 42 to 54 gas on positive `stock` and `restock` but adds 34 on `refund`. The TSVs include every win, tie and loss. A positive `delta` means the candidate paid more.

The first three sized builds save gas on deployment and over the whole trace. Per-method results vary. For positive transfers with both balances stored, `toRight` saves 14 gas. Storing only `right` makes the same transfers cost 19 more than Lithe. Both versions tie Solar on `toLeft`. In Warehouse, plain `onHand` and `returned` cost 22 and 21 more than Solar. The sized router tests move selectors on view calls with an extra 32 bytes, where all three builds cost 43 to 88 extra gas relative to the best reference.

## Reconstructing one balance

The optional `--derive shelf` computes `shelf = total - (dock + recovery)` in Warehouse. The [Lean theorem](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Proof/Inventory/Derived.lean) covers an arbitrary number of fields within the layout and routing limits. Every partial sum is bounded by the conserved total. Constructor writes skip the omitted field. Transfers between stored fields use the ordinary two-write body. When the omitted field funds a transfer, the code reuses the loaded destination balance in the funding check and writes just that destination.

For Warehouse, deriving `shelf` saves 25,426 gas on deployment and 32,459 over the 50 calls compared to the sized three-slot layout. Each plain `onHand` call costs 2,111 more because of the second cold read and additional arithmetic. Compared with references that also omit `shelf`, positive `stock` and `restock` cost 16 more than Lithe, while positive `refund` saves 3 against Solar.

[Four](Four.hence) also exercises a transfer between two physical slots while the third stored slot remains untouched. [Solo](Solo.hence) has one view, a fixed total and no physical storage. It pays 2,186 extra gas on deploy and 27 extra per successful call relative to Solar. The general router still checks argument size and the read body computes the difference from zero.

`--derive` uses the sized router. It requires a view method, nonzero final selector bytes for all views, one-byte jump targets and at most 256 distinct physical slots. It cannot be combined with `--kept` or a standard router. The default layout is unchanged.

## Reproduction

From the repository root with fresh output paths, install the pinned tools once and generate the packages.

```sh
python3 bench/toolchain.py
python3 scripts/inventory.py examples/inventory/Inventory.hence --out .work/Inventory --router standard
python3 scripts/inventory.py examples/inventory/Warehouse.hence --out .work/Warehouse --router standard
python3 scripts/inventory.py examples/inventory/Inventory.hence --out .work/SizedInventory --router sized --order toLeft toRight leftBalance rightBalance
python3 scripts/inventory.py examples/inventory/Inventory.hence --out .work/OneInventory --router sized --order toLeft toRight leftBalance rightBalance --kept right
python3 scripts/inventory.py examples/inventory/Warehouse.hence --out .work/SizedWarehouse --router sized --order refund stock restock inbound onHand returned
python3 scripts/inventory.py examples/inventory/Warehouse.hence --out .work/DerivedWarehouse --router sized --order refund stock restock inbound onHand returned --derive shelf
python3 scripts/inventory.py bench/results/inventory/Four.hence --out .work/Four --derive shelf
python3 scripts/inventory.py bench/results/inventory/Solo.hence --out .work/Solo --derive dock
python3 bench/inventory.py .work/Inventory --check bench/results/inventory/base-Inventory
python3 bench/inventory.py .work/Warehouse --check bench/results/inventory/base-Warehouse
for pkg in SizedInventory OneInventory SizedWarehouse DerivedWarehouse Four Solo; do
  python3 bench/inventory.py ".work/$pkg" --check "bench/results/inventory/$pkg"
done
```

To replay a received package, run `python3 scripts/verify_inventory.py examples/inventory/Inventory.hence .work/Inventory` with the approved source and corresponding folder. The benchmark separately checks the six manifest digests, source and image literals in the certificate, ABI, selectors and layout. Only the verifier replays the Lean proof.

The benchmark accepts other packages in this format. Use `--write PREFIX` to save a JSON record and TSV. `--check PREFIX` reruns the transactions and compares both files. `--candidate-only` checks the candidate when the method names cannot be used in a reference language. `--omit SLOT` changes only the references and derives one field as the total minus all other fields. The published rows use matching physical layouts throughout.

## Controls and limits

* The [toolchain](../../toolchain.py) pins Anvil 1.4.4, solc 0.9.0, Solar 0.3.1 and Lithe 0.7.0. The 17 reference builds use solc via IR and legacy with CBOR disabled, Solar gas and size modes, each at 1, 200, 10000 and 1000000 runs, plus Lithe targeting Prague. All executions use the same private Cancun node. Identical init and runtime images share a run.
* Each JSON holds the reference Solidity and Lithe generated from the plan, compiler labels, image hashes, calls, expected outputs, intermediate balances and raw per-build gas. Reference code checks available funds before using unchecked arithmetic. The fixed total fits one uint256, so adding a valid amount to a different field cannot overflow. All selectors are recomputed from ABI signatures.
* A Python integer model computes expected outcomes and applies each successful transfer. After each transaction the harness checks all physical fields and view methods. It compares raw return or revert data, status, emitted logs and nested calls. Each variant starts from the same snapshot. The charged gas is the receipt's `gasUsed`, including intrinsic gas and any capped refund. The extra constructor rejection with value is reported separately.
* Inventory covers 35 calls, Warehouse and Four cover 50 each and Solo covers 10. The sequences include malformed, unknown and value-bearing requests, missing and truncated arguments, both one-byte and full-word view suffixes, zero amounts, partial and full transfers, insufficient funds and a uint256 maximum. For arbitrary input plans the generator reports transfers that its history could not fund in `unexercisedPositive`.
* Every zero-value case is separately traced as a STATICCALL using a temporary caller supplied only to `debug_traceCall`. Its address and calldata match the ordinary test. Successful reads, empty reverts and the static-write exception are distinguished. These probes contribute no gas to the transaction totals.
* These are fixed histories with many refusals. Their totals depend on method order, initial balances, calldata, state transitions and the frequency of each operation. The comparisons cover the specific generated references and settings above.

## Selecting a plan from observed operations

The optional `--profile` uses one successful creation followed by the exact raw transactions in each record above. The optimizer handles malformed and reverting requests, warm accesses within a transaction, zero writes and capped refunds. It proposes a plan before the normal Lean replay. The proof covers arbitrary histories under the same initial conditions. The gas ranking is an estimate checked here by execution. The histories used to select the plans are also used for measurement, so these totals describe the supplied workload.

| Profile | Candidates scored | Omitted field | Physical slot 0 | Previous plan, deploy + calls | Selected deploy | Selected calls | Selected total | Best reference total |
|---|---:|---|---|---:|---:|---:|---:|---:|
| [Inventory](BestInventory.tsv) | 64 | left | right | 893724 | 78377 | 815347 | 893724 | 894762 |
| [Warehouse](BestWarehouse.tsv) | 2484 | shelf | recovery | 1296081 | 112675 | 1183203 | 1295878 | 1298959 |
| [Four](BestFour.tsv) | 3456 | dock | shelf | 1376225 | 138516 | 1220829 | 1359345 | 1362424 |
| [Solo](BestSolo.tsv) | 4 | dock | none | 274054 | 59381 | 211544 | 270925 | 271650 |

Previous plans are OneInventory, DerivedWarehouse, Four and Solo, respectively. The references are rebuilt for the selected storage layout and retain their compilers' own dispatch strategies. Each trial includes the same 17 reference builds. The optimizer searches Inventory templates only. Equal-size slot keys above zero keep declaration order. Within each available template the search in this table covers each choice of omitted coordinate, slot zero and method order compatible with the dispatcher. The selector of every read in these four examples has a nonzero final byte. For larger workloads the [search](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/inventory_profile.py) uses a frequency heuristic described in the [compiler documentation](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/inventory/README.md).

In Inventory the two choices of first move tie. Four spends an extra 216 gas deploying and saves 17,096 across calls compared with the earlier layout. The best Solar build still saves 194 gas over Four's reads. The [single getter](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/Proof/Inventory/Constant.lean) proves the returned word equals the only coordinate in every valid state and needs 28 runtime bytes. Against Solar it saves 628 gas on deployment and 13 on ordinary reads. A call carrying ETH costs 20 more because both checks share a single branch.

The following commands rebuild the four selected packages. All old packages remain reproducible with the earlier commands. The last two checks compare the estimated gas of every deployment and individual call to the Anvil receipt, and rerun the selection for the four winners.

```sh
r=bench/results/inventory
for name in Inventory Warehouse Four Solo; do
  src=examples/inventory/$name.hence
  prior=base-$name
  if [ ! -f "$src" ]; then src=$r/$name.hence; prior=$name; fi
  python3 bench/profile_inventory.py "$r/$prior.json" --output ".work/$name.json"
  python3 scripts/inventory.py "$src" --out ".work/Best$name" --profile ".work/$name.json"
  python3 bench/inventory.py ".work/Best$name" --check "$r/Best$name"
done
python3 bench/profile_inventory.py "$r"/*.json
python3 bench/profile_inventory.py --winner "$r"/Best*.json
```
