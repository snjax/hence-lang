# Small optimizer studies

[ThreePool](../../examples/core/ThreePool.hence) calls the same pricing code from a quote and a trade. Both read the fees. The trade also checks a switch packed into the same storage word. How many times should the EVM read that word?

## A small reproduction

Start with [Steps](Steps.hence). Set a rate and a minimum, then call `accepted(amount)`. On success the caller checks the minimum and the shared function applies three fees. The two fields occupy the same word.

| Trace of a successful call | Without forwarding | With forwarding |
| --- | ---: | ---: |
| First read of the word | 2,100 | 2,100 |
| Second read inside the shared function | 100 | 0 |
| Change in the rest of the call | | +1 |
| Net saving | | 99 |

The [forwarding pass](../../backend/core/forward.py) looks for a scalar word read on every path into a shared function. It can move a short, private argument check to the caller before the load. It passes one extra stack argument when a caller also needs that word. Each call site starts with an actual load. The [simplifier](../../backend/core/opt.py) removes the load if the value is still available. A write to another field of that word invalidates it. So does an external call with unknown effects.

[Quote](Quote.hence) is the control. With one bounded fee the compiler can inline the expression and already shares the read. [Gated](Gated.hence) checks that a refused `quote(0)` still pays for zero reads. The same input to `accepted` may read the minimum first.

## Run the studies

Use a checkout with the engine built and the [benchmark tools](../../docs/gas.md#what-is-compared) installed. Run from the repository root.

```sh
python3 -B scripts/test_core_size.py
python3 -B bench/studies/check.py
python3 -B bench/core_gas.py bench/studies/Steps.hence \
  off=tree:.,packing=true,forward=false on=tree:.,packing=true --detail --out steps.json
```

The script compares receipts, status, return data and logs across builds for the first four studies. For Coins, Scale, Select, Times and Quot it sends explicit calldata with known answers. Inspect `runs.on.calls[].accesses` in the JSON for instruction offsets, slots, cold reads and external call boundaries in the outer frame. To verify the actual creation and runtime bytes of a study, run the following command with its name.

```sh
python3 -B scripts/core.py build bench/studies/Steps.hence .work/study-Steps --jobs 3 --json
```

The measurements below use the same calls for each pair. Negative numbers mean cheaper. The gas column excludes deployment. The size column counts runtime bytes.

| Case | Change being measured | Bytes | Deployment Δ | Calls | Gas Δ |
| --- | --- | ---: | ---: | ---: | ---: |
| [Quote](Quote.hence) | Forwarding with an inlined body | 184 → 184 | 0 | 40 | 0 |
| [Steps](Steps.hence) | Pass a packed word into a shared body | 411 → 409 | −432 | 39 | −879 |
| [Gated](Gated.hence) | Check arguments before the shared read | 417 → 417 | 0 | 40 | −1,116 |
| [Credit](Credit.hence) | Existing zero-amount shortcut | 130 → 145 | +3,242 | 40 | −31,004 |
| [Coins](Coins.hence) | Use the enum bound to validate an ABI word | 79 → 54 | −5,406 | 40 | −2,160 |
| [Scale](Scale.hence) | Precompute two thresholds | 95 → 76 | −4,130 | 34 | −2,822 |

For the first three rows toggle `forward`. For Credit toggle `identity`. Coins and Scale compare with the previous compiler at `cb167f9d4`. To repeat those rows, use an absolute source path in the new tree and point the first build at a separate, built checkout of that revision. The standalone runner checks more edge cases than the measured histories include.

* Credit still emits the event on a zero move. Skipping its reads and writes adds up to 32 gas on a positive move. Steps and Gated have individual increases of up to 3 and 11 gas respectively.
* Coins accepts only the three raw words 0, 1 and 2. All are canonical `int128` values. The [ABI pass](../../backend/core/cfg.py) keeps the minimum length check. A signed comparison, a left-aligned `bytesN`, a typed error or an earlier effect prevents this substitution. The runner checks 202 calls, including trailing bytes and malformed indices.
* Scale tests `amount * unit <= cap` with a positive constant unit chosen by a condition. [Lowering](../../backend/core/nat.py) selects the threshold `floor(cap / unit)`. For a strict bound and a positive cap it uses `floor((cap - 1) / unit)`. All divisions happen at compile time. Fourteen boundary tests include a product that wraps to zero in a single word.
* [Select](Select.hence) exercises a read with a variable index after loading three fixed slots. A prototype picked the answer from the stack using two equality checks and XOR masks. A successful quote saved 42 gas, but deployment rose by 3,890. In the full pool the extra stack work raised the cost of 100 calls by 5,916 and deployment by 4,538. The compiler keeps the indexed read. The runner checks initialization, all three indices and an invalid index.

## From source to EVM traces

Solar runs [common subexpression elimination](https://github.com/paradigmxyz/solar/blob/v0.3.1/crates/codegen/src/mir/transform/cse.rs) and [local reuse on the EVM stack](https://github.com/paradigmxyz/solar/blob/v0.3.1/crates/codegen/src/backend/evm/ir/passes/block_cse.rs). Its [stack scheduler](https://github.com/paradigmxyz/solar/blob/v0.3.1/crates/codegen/src/backend/evm/ir/passes/stack_reschedule.rs) searches for a cheaper order while preserving the order of storage and memory operations. Lithe's [MIR builder](https://github.com/celestiaorg/lithe/blob/v0.7.0/src/gen/mir/build.rs) tracks known slot values, possible aliases and pending writes. Its [emitter](https://github.com/celestiaorg/lithe/blob/v0.7.0/src/gen/mir/emit.rs) uses last uses to decide which values have to survive. These led to two separate experiments in Hence. One passes an expensive storage read into a shared function. The other [recomputes cheap context values](../../backend/core/outline.py) such as the timestamp in the caller when they would otherwise travel back alongside another result.

For the first `exchange(0, 1, …)` in the 39-call history, the old pool loaded slot zero at offsets `0x463`, `0x1840` and `0x1fd6`. At `16d168154` the pool loads it once at `0x43e`. At `ccb163137` that single read is at `0x529`. The two token calls remain. It reads the two packed reserve words again after those calls before writing them. For the first `get_dy` the number of reads of slot zero falls from two to one.

The busy history runs 100 transactions including 90 quotes and trades. The gas columns below cover selected instruction groups in the pool. Total gas includes the rest of the transaction and refunds.

| Image | Cold SLOAD | Warm SLOAD | SLOAD gas | SSTORE gas | Stack gas | Jump gas | Total gas |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Hence at `cb167f9d4` | 517 | 407 | 1,126,400 | 546,600 | 212,564 | 47,362 | 7,401,629 |
| Hence at `16d168154` | 517 | 243 | 1,110,000 | 546,600 | 204,189 | 46,462 | 7,372,099 |
| Hence at `ccb163137` | 397 | 242 | 857,900 | 506,600 | 208,525 | 49,703 | 7,088,486 |
| [Solar gas/10000](../core/ThreePool.sol) | 397 | 0 | 833,700 | 506,600 | 256,880 | 111,122 | 7,160,847 |
| [Solar gas/10000/tight](../core/variants/tight/ThreePool.sol) | 296 | 68 | 628,400 | 486,400 | 281,865 | 129,611 | 6,987,372 |
| [Lithe](../core/ThreePool.lithe) | 397 | 0 | 833,700 | 506,600 | 275,323 | 172,118 | 7,247,956 |

The reference sources explicitly pass packed parameters to pricing and choose their storage layout by hand. The tight Solidity variant stores all reserves in one word and all accrued fees in another. The Solidity and Lithe versions require ramp end times below 2^56. Hence accepts a full ABI word for that argument. See the [comparison limits](../../docs/gas.md#what-is-compared).

## Full-width arithmetic and storage

[Quot](Quot.hence) computes a rounded quotient even when the intermediate product takes two words. The division code obtains the remainder from the high and low words with `MULMOD` and `ADDMOD`. Across 252 calls it saved 16,902 gas and reduced runtime from 206 to 190 bytes. The regression suite changes the modular instructions and checks that the verifier rejects the altered programs.

[Epoch](Epoch.hence) sets a cutoff 60 days after deployment. At the largest possible block timestamp that sum needs 257 bits. A constructor-only number can now occupy two constants in the runtime. The verifier checks the order, values and locations of both words. This reduced Epoch from 105 to 73 bytes. The pool uses the same representation for its cutoff. When a method must emit a timestamp through a single ABI word, an unrepresentable result can still revert. The specification and the ABI decide which results fit.

[Times](Times.hence) stores a rate and a deadline. The compiler packs a deadline into the unused space next to a frequently read value when the estimated cost justifies it. A reserved bit pattern redirects reads to a second word for larger values. A transition back to the short form clears the second word once. Consecutive short writes skip it. The regression checks exercise both directions, the reserved pattern itself and the maximum ABI value.

In the pool the reserved value is `2^65 - 1`. The [boundary runner](deadlines.py) compares calls with and without the layout on the same chain. The 31 observations agree, including the return to a small deadline after a large one. Compared with separate storage, a quote saves 4,093 gas on the short path and 1,985 on the long path. Reading just the end time costs 53 extra gas on the short path. One long `ramp_A` costs 12,415 more.

## Choosing the default

Run the comparison from the repository root with the benchmark dependencies installed.

```sh
python3 -B bench/studies/deadlines.py
python3 -B bench/studies/frontier.py
python3 -B bench/studies/frontier.py --cross
python3 -B scripts/test_core_clock.py
python3 -B scripts/test_core_division.py
```

The [settings comparison](frontier.py) checks deployment, 30 successful calls, all 39 calls and 100 calls on a fresh pool. At `ccb163137`, 9 of 22 alternatives cost more on at least one measure without improving any, 1 tied and 12 traded savings on one measure for regressions on another. For example, `byte_price=2` saved 4,764 gas on the busy history at an extra 62,496 gas for deployment. These measurements apply to the tested histories and settings. Only the [verified package benchmark](../../docs/gas.md#3pool-regression-check) updates the published figures.

The `--cross` run combines four search widths with five choices of byte price and result count. Of 20 combinations, 14 traded one total for another and 4 only increased costs. At `width=128,byte_price=2.75` with two or three results, deployment fell by 14 gas. The three call totals fell by 248, 229 and 874 gas respectively. Both configurations made 6 of the 139 calls more expensive by up to 33 gas. The last two columns report the count and largest increase. We kept the default width of 48.

The compiler now omits unused returns, schedules shared calls together and places adjacent blocks to avoid jumps. Compared with `a46e92d67`, the combination reduced deployment by 4,106 gas and the busy history by 762. No individual receipt increased across the two histories.

Three experiments illustrate why an attractive local change can stay out of the compiler.

* Skipping unchanged fee writes saved 86 gas on `donate_admin_fees`. The checks increased deployment by 66,392, the 39-call history by 1,220 and the busy history by 2,048.
* Selecting a weighted sum directly saved 43 gas in a small case but added 5,310 over the busy history.
* Giving each coin a different field width let two coins share a slot. One prototype saved 281,448 gas on the busy history relative to the earlier packed build with a 64-bit clock. This experiment changed the storage layout. The current certificate assigns one width to a field across all keys. Using the prototype would require a proof of each key's width and of non-overlap across keys. Its results are excluded from the verified table.
