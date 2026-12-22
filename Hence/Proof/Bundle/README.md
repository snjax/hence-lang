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

When that scan fails, the generator tries [CallTargets](../../IR/Auto/CallTargets.lean) automatically. Both certificates prove the same `Executes` statement. By default, the kernel evaluates the chosen scan on the fully linked images. A failed proof stops package creation.

* Every reached opcode must be supported. The checker decodes all PUSH widths and can prove that inline data or a metadata suffix is unreachable. The full image remains available to `CODESIZE` and `CODECOPY`.
* Every `CALL`, `STATICCALL` and `DELEGATECALL` that enters a frame must use code at a plan address outside the precompile range. The checker tracks constants through stack shuffles and folds addition, multiplication and left shifts modulo 2²⁵⁶. The graph resolves unsigned less-than comparisons on known values. An unknown condition requires both sides of a conditional jump. A known condition selects the exact successor. Targets use the low 160 bits. After a call, analysis resumes with an unknown status.
* For example, a storage flag can select between two implementation addresses. Either implementation must be present even if a test call would select only one. An unconstrained address loaded directly from storage fails this check.
* The checker first tries a short walk of 64 instructions and eight binary splits per path. For longer paths and loops, a worklist proposes an invariant over the program counter, abstract stack and a bounded set of memory words. Each PC can have many incoming stacks. At a `JUMPDEST` the analysis retains jump destinations and installed addresses, including words with a matching low 160 bits. If that graph fails, a second pass also retains the top two operands at joins followed by a push, `ADD`, `MUL` or `BYTE`. This covers optimizers that construct a call address by adding a selected offset to a base. Forgetting other words lets the first pass handle counting loops.
* The graph also tracks packed dispatch tables. For an `AND` with a known top operand below 32, it checks every possible index from zero through that operand. This can include extra indices for a sparse mask. A `BYTE` with known arguments uses the exact EVM byte, including zero for out-of-range indices.
* In the first two passes, if `CODECOPY` copies exactly 32 bytes from a known code offset to a known memory offset, a matching `MLOAD` can recover that word. Its bytes come from the full linked image, including EVM zero padding. Only intervening `PUSH0` through `PUSH32` preserve this fact. A write, call, jump or even a `JUMPDEST` discards it. A subsequent full copy establishes a new fact. All memory expansion and exceptional halts use the ordinary machine semantics.
* A third pass handles address tables held in memory. It tracks up to four recent `MSTORE` words whose low 160 bits identify installed code. At joins it retains word-aligned offsets and small bounds from 2 through 31 in addition to the first pass's constants. A matching `MLOAD` recovers a fact only after the proof establishes all 32 bytes. The checker preserves disjoint words across `MSTORE` and `MLOAD` and drops overlapping entries, even on a one-byte overlap. An unknown offset discards all entries. Only instructions proved to leave memory unchanged can carry this table further. Copies and all calls clear it, including a refused call.
* The graph check requires the entry state and validates every successor of every proposed state. A missing edge cannot certify a prefix. Each pass allows at most 32,768 worklist pops and 32,768 queued successors in total, with at most 96 stack entries per processed state. A budget overrun discards the entire proposal. These are limits on proof search only. The resulting theorem covers arbitrary runtime gas and any finite history.
* Unsupported instructions, unresolved call targets, or incomplete graphs fail closed. Address tracking through arbitrary memory writes or storage updates is outside this analysis. Always check the exact linked image. Replacing a short literal by a full address can change the code emitted by the optimizer.

Set the top-level JSON field `"closed": false` only when requesting the narrower deployment and link certificate, for example when a target comes from storage. The CLI states the remaining execution assumption. The chosen mode is recorded in the regenerated plan.

## Native runtime evaluation

Kernel evaluation can be expensive on large state graphs. To accept Lean's native evaluation of the runtime coverage predicate, explicitly select it in both commands.

```sh
hence build input.json .work/Release --engine bundle --trust native
hence verify input.json .work/Release --engine bundle --trust native
```

The checker requires exactly one additional `native_decide` fact, owned by the generated `closed` theorem and used by `executes`. It records the axiom, its type and the proof digest in `trust.json`. This adds the native evaluator and compiler to the trust assumptions. Constructor, gas and individual link theorems must still have only standard axioms. The verifier regenerates all files and compares the report after replay. The default policy keeps the strict package format and rejects native packages. Partial plans cannot use this option.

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

## Reproduce the pool cases

```sh
python3 -B scripts/test_code_coverage.py --pools
```

The pinned compiler matrix covers 18 variants each of [V1](../../../bench/V1.sol) and [Stable](../../../bench/Stable.sol), linked to compiled token images at the benchmarks' addresses. These are runtime checks with known installed tables. All 36 solc, Solar and Lithe images pass. The Lithe versions of [V1](../../../bench/V1.lithe) and [Stable](../../../bench/Stable.lithe) store addresses in memory before reading them inside a loop. Removing any required token must fail in the solc viaIR/200 and Lithe cases.

The script also recompiles 34 variants at full CREATE addresses. All 17 Stable and 17 V1 variants pass this check. V1 Solar gas/1 carries an address difference through two jumps before adding it to the base address. In the solc viaIR/1 builds the compiler places address literals in the code section. Removing any required token from the installed table must still fail for solc viaIR/1, Solar gas/1 and Lithe. For V1 viaIR/1, the script additionally proves three copying deployments and independently verifies the package with `--trust native`. No token issuance, swaps or economic properties are certified by this check.
