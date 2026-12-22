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

By default the generator checks **every** installed image, including calls absent from `links`. Cycles and self-calls are allowed. The fast [literal scan](../../World/CodeDirect.lean) handles targets pushed immediately before a gas argument from `GAS` or a push. Its certificate format stays unchanged.

When that scan fails, the generator tries [CallTargets](../../IR/Auto/CallTargets.lean) automatically. Both certificates prove the same `Executes` statement. The kernel rechecks the chosen scan on the fully linked images. A failed proof stops package creation.

* Every reached opcode must be supported. The checker decodes all PUSH widths and can prove that inline data or a metadata suffix is unreachable. The full image remains available to `CODESIZE` and `CODECOPY`.
* Every `CALL`, `STATICCALL` and `DELEGATECALL` that enters a frame must use code at a plan address outside the precompile range. The checker follows both sides of conditional jumps, tracks constants through stack shuffles, folds addition and multiplication modulo 2²⁵⁶ and considers both outcomes of comparisons. Targets use the low 160 bits. After a call, analysis resumes with an unknown status.
* For example, a storage flag can select between two implementation addresses. Either implementation must be present even if a test call would select only one. An unconstrained address loaded directly from storage fails this check.
* The stack analysis allows up to 64 instructions and eight binary splits per path. Unknown targets or exhausted analysis budgets leave the proof unresolved. Literal calls and local images have separate scans without that path limit. The resulting theorem allows arbitrary runtime gas and any finite history.

Set the top-level JSON field `"closed": false` only when requesting the narrower deployment and link certificate, for example when a target comes from storage. The CLI states the remaining execution assumption. The chosen mode is recorded in the regenerated plan. Rebuild older packages to obtain the new format.

## Scope

* `certified.deployed ledger free` gives all constructor receipts and activations, installed code, exact storage at each new account, balances and the unchanged state of other addresses. It assumes validated outer transactions and vacancy as defined by `Proof.Account.vacant`. The model projects out fee settlement and EOA nonce updates.
* `certified.lifetime` transports installation and proven runtime behaviours through each supported `World.series`, including nested and reverted frames. An unsupported history does not satisfy the premise.
* In the default mode `executes` supplies the receipts and final journal for every finite sequence of frame invocations rooted at plan addresses. It proves one receipt per invocation and preserves `certified.lifetime`'s observations. The proof needs no prior results or gas lower bounds. A receipt can record a revert or an exceptional halt. Method semantics still require the corresponding `Implements` certificate. This result uses frame inputs and omits transaction signatures, fees and upfront value transfers.
* `invoke0` and subsequent site lemmas start at the declared PC of the actual caller. They express `eval` through `dispatch` for arbitrary stacks, budgets, memory, warmth, depth and static flags. A callee certificate is required, for example `Implements.pure cert.actual` with a verified library. The proof propagates `none` when the child is unsupported. It makes no reachability or call-site coverage claim.
* `certify_bundle` uses local constructor receipts if present and otherwise checks by reduction. `bind_bundle` checks literal links. Both expand to ordinary Lean proofs. The output has no runtime assertions about uncertified business logic.

## Reproduce the proxy case

With the pinned [benchmark tools](../../../bench/toolchain.py) installed, run the following command from the repository root.

```sh
python3 -B scripts/test_code_coverage.py --bundle
```

The regression checks 17 solc and Solar builds of [TokenProxy](../../../bench/TokenProxy.sol) with two compiled [FixedToken](../../../bench/FixedToken.sol) images. Removing either image must fail for each build. For the solc viaIR proxy with metadata it also proves three CREATE transactions and independently replays the generated package. The deployment uses the default copying constructors and fresh storage. Its gas total excludes the Solidity constructors' token issuance and events. The test establishes execution coverage and leaves token accounting, upgrade authorization and reentrancy to separate properties.

The tests cover a constructor writing a slot, all three call modes, a 256-byte runtime and an unlisted recursive call. Negative cases alter the placement, code, gas, post-state, call-site declarations and network directly in Lean, bypassing the manifest validator. A separate CLI check rejects a dynamic target in default mode.
