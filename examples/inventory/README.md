# Moving reserves between fields

The [Inventory](Inventory.hence) has two residues and four methods. [Warehouse](Warehouse.hence) adds a third remainder, changes the permitted directions, and publishes six methods. Both sources use a single compiler and a single call sequence theorem. Any address can invoke methods from these training examples. For tokens with owners, there is [specification](../tokens).

```
state left, right: UInt
constructor() { left = 100 }
invariant left + right == 100

transition shift(src: storage UInt, dst: storage UInt, n: UInt) {
  require n <= src
  src -= n
  dst += n
}

external view leftBalance() = left
external toRight(amount: UInt) = shift(left, right, amount)
```

The external method accepts only the amount. The internal junction associates field names with `src` and `dst` parameters. The result is given by simultaneous equations. Missed fields when created are zero. Without the `invariant` string, the compiler outputs the stored amount from the constructor, and if there is a string, checks it. In this profile, each movement connects two different fields. The sum of all balances must be placed in one word, so enrollment after checking the balance does not require a separate overflow check.

## Assembly and independent inspection

Commands are run from the root of the repository with new output directories.

```sh
python3 scripts/inventory.py examples/inventory/Inventory.hence --out .work/Two \
    --order toLeft toRight leftBalance rightBalance
python3 scripts/inventory.py examples/inventory/Inventory.hence --out .work/One \
    --order toLeft toRight leftBalance rightBalance --kept right
python3 scripts/inventory.py examples/inventory/Warehouse.hence --out .work/Three \
    --order refund stock restock inbound onHand returned
python3 scripts/verify_inventory.py examples/inventory/Inventory.hence .work/One
python3 scripts/test_inventory.py --controls-only
```

By default, a field is saved for each remainder in the order of the announcement. The `--kept right` option stores only `right` in slot 0. Reading `left` returns `100 - right`. The initial value of `right` is zero and the constructor misses the record. This choice changes the physical layout. For an already deployed system, switching to a different layout requires separate migration and proof of state transfer.

With the `--router auto`, the generator first tries compact dispatching. Calls shorter than 36 bytes go straight to read checks. For each reader selector, the last byte must be non-zero, otherwise a short input with a zero addition could match with it. Long calls retain access to all reading methods. If the optimization conditions are not met or the transition address is not placed in a byte, the generator selects `standard` with length checks for each method. Storage compression requires a compact route. The `--router sized` and `--router standard` record the selection manually. In `sized`, priority is within each group of methods.

## What certifies the package

[Certified](../../Hence/Proof/Inventory/Certificate.lean) connects the literal bytes of the source, initcode and runtime. The verifier builds the required statement anew, checks ABI and manifest, runs Lean from `--trust=0`, and repeats the module check through `leanchecker`. `python3 scripts/check.py --bundle` is used for complete repetition of dependencies.

- The design is tested against an arbitrary gas budget, amount and access list, and there's clear proof that successful deployment is achievable.
- For each input, exactly one ABI or revert method is proven to belong to the method. For the method, the result, transition, gas cost, heating slots and revert, including gas shortage and static call, are checked.
- [History.](../../Hence/Proof/Inventory/History.lean) allows any finite number of calls, transaction changes, and parental discards of the call result, and each prefix retains a match between stored words and mathematical residues.
- The proof uses local semantics `Storage.run` and `Deployment.run` for a subset of Cancun. The profile allows reading and moving fixed scalars, a maximum of 256 directly stored fields. External calls, arbitrary formulas and ownership of addresses in this profile are absent.

[Measurements on Anvil](../../bench/results/inventory/README.md) also takes into account rejected calls. The order of comparisons affects the gas. The different storage options should be compared based on the selected load and the cost of reading the computed balance.

## Automatic choice of loading

```sh
python3 scripts/inventory.py examples/inventory/Warehouse.hence --out .work/Tuned \
    --profile examples/inventory/operations.json
python3 scripts/verify_inventory.py examples/inventory/Warehouse.hence .work/Tuned
```

The profile contains one deployment and an ordered `calls` array. Each element sets a new transaction, such as `{"method":"stock","amount":20}` or `{"method":"inbound"}`. The raw `{"data":"0x00"}` data allows for deflected inputs. The default `value` field is zero. The compiler evaluates the Cancun gas on a sufficient budget, without access lists, taking into account the initial residues, changes and returns of gas. The estimate includes the cost of the code and transactions. At equal amounts, a lower deployment cost is given priority, followed by a smaller runtime.

The `--profile` option chooses the storage scheme, the slot with the index 0, the type of dispatcher and the order of methods. It is used without `--order`, `--kept`, `--derive` and fixed controller. `--router constant` is available for a single field with a single reading method. His [proof](../../Hence/Proof/Inventory/Constant.lean) deduces the answer from the law of conservation. For other cases, `--derive shelf` allows you to explicitly calculate `shelf` by subtracting the remaining balances from the total amount.

With the number of methods up to 6, fields up to 5 and calls up to 100, all the order of methods in the selected templates are sorted out, with grouping by type in `sized`. In large examples, instead of a complete search, the order of the announcement, the frequency of calls and the rearrangement of the last reading are used. If there are more than 5 fields, the first and most popular stored fields claim slot 0. The search looks at tight layouts. The remaining fields follow in the order of the announcement. Evaluation is for choice only. Before issuing the package, the usual certificate for all valid histories is checked. Profile and Python evaluator are not involved in the proof. The optimality of the price is not proved.
