# Checking a bundle

Run from the repository root.

```sh
python3 scripts/bundle.py input.json .work/deployed
python3 scripts/bundle.py input.json .work/deployed --check
python3 scripts/test_bundle.py
```

The first command writes a fresh output directory after compiling the generated theorem with Lean at trust level zero, checking its axioms and replaying the module with `leanchecker`. The second recomputes the entire output from the inputs, compares every byte and replays the regenerated proof. It never runs Lean files from the supplied output directory.

A minimal manifest can use the following inputs. Put `00` in `leaf.hex` and `5f5f5f5f7300000000000000000000000000000000000000005afa00` in `caller.hex` next to the manifest.

```json
{
  "sender": "0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266",
  "nonce": 0,
  "items": [
    {"name": "Leaf", "runtime": "leaf.hex"},
    {"name": "Caller", "runtime": "caller.hex",
     "links": [{"target": "Leaf", "kind": "STATICCALL", "pc": 4, "fill": true}]}
  ]
}
```

Each item is one zero-value CREATE transaction, in nonce order. Names identify artifacts. The optional `address` pins a particular CREATE address. Unless given `creation` as a path to hex, the tool wraps runtime bytes with a nonpayable copying constructor and computes the minimum gas for that constructor. For a custom constructor, supply `paid` as the claimed cost, `limit` if different and `stores` as ordered `[slot,value]` pairs over fresh storage. The kernel checks the exact initcode, emitted bytes, entire final constructor state and gas. The JSON adapter handles an empty access list and no constructor logs. For other receipts use the Lean API directly.

Links use the byte offset of a `PUSH20` followed by `GAS` and `CALL`, `DELEGATECALL` or `STATICCALL`. They check fixed bytes by default. Set `fill` only for a zero placeholder and an automatic constructor. The resulting transaction and runtime bytes are in `plan.json` and individual hex files.

## Scope

* `certified.deployed ledger free` gives all constructor receipts and activations, installed code, exact storage at each new account, balances and the unchanged state of other addresses. It assumes validated outer transactions and vacancy as defined by `Proof.Account.vacant`. The model projects out fee settlement and EOA nonce updates.
* `certified.lifetime` transports installation and proven runtime behaviours through each supported `World.series`, including nested and reverted frames. An unsupported history does not satisfy the premise.
* `invoke0` and subsequent site lemmas start at the declared PC of the actual caller. They express `eval` through `dispatch` for arbitrary stacks, budgets, memory, warmth, depth and static flags. A callee certificate is required, for example `Implements.pure cert.actual` with a verified library. The proof propagates `none` when the child is unsupported. It makes no reachability or call-site coverage claim.
* `certify_bundle` uses local constructor receipts if present and otherwise checks by reduction. `bind_bundle` checks literal links. Both expand to ordinary Lean proofs. The output has no runtime assertions about uncertified business logic.

The test fixture uses a constructor writing a slot, all three call modes and a 256-byte runtime. Negative cases alter the placement, code, gas, post-state and call-site declarations directly in Lean, bypassing the manifest validator.
