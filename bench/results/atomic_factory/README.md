# Atomic Market factory

The [benchmark](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/atomic_factory.py) mines the same five transactions for each distinct factory on Cancun Anvil 1.4.4. Each row below uses the build with the lowest **sum of all five receipts** for its compiler. Gas includes intrinsic costs. The [full table](gas.tsv) gives all 66 configurations, covering 30 distinct pairs of deployment and runtime bytes. Identical pairs share measurements.

| Factory build | Init / runtime bytes | Deploy | Empty lookup | Create | Full lookup | Duplicate | Sum |
|---|---:|---:|---:|---:|---:|---:|---:|
| Hence compact | 3,333 / 3,319 | 770,522 | 23,408 | 759,733 | 23,408 | 23,442 | 1,600,513 |
| Solar gas 1, suffix, raw | 3,369 / 3,355 | 778,306 | 23,421 | 759,816 | 23,421 | 23,487 | 1,608,451 |
| solc viaIR 1, suffix, raw | 3,421 / 3,406 | 789,353 | 23,491 | 759,862 | 23,491 | 23,541 | 1,619,738 |
| Lithe Prague, literal | 4,135 / 4,111 | 941,787 | 23,506 | 782,827 | 23,506 | 23,520 | 1,795,146 |

Of the 7,938 gas difference between Hence and the lowest total Solar build, 7,784 comes from deployment. Looking across Solar configurations independently, the cheapest lookup costs 23,420, creation costs 759,804 and duplicate rejection costs 23,469. The gap for a single successful creation is only 71 gas. The Lithe row measures one implementation with a separate nonce counter. These measurements apply to the listed programs and workload.

## Reproduce

From the repository root, install the [pinned compilers and Anvil](../../toolchain.py) and compare a fresh run with the table byte for byte.

```sh
python3 bench/toolchain.py
python3 -B bench/atomic_factory.py --check
```

Omit `--check` to print the TSV or use `--write` to refresh it. The runner pins the exact [Market initcode](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/market.creation.hex) and [runtime](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/market.runtime.hex) by SHA-256. It builds the [compact Hence factory](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/atomic_factory.py) and two external implementations.

* The [Solidity template](../../factory/AtomicFactory.sol.in) uses the same address-indexed storage, CREATE and strict setup checks in inline assembly. solc 0.9.0 viaIR and legacy and Solar 0.3.1 gas and size each run at 1, 200, 10,000 and 1,000,000 optimizer runs. In `literal` builds the compiler embeds a bytes literal and provides the constructor. In `suffix` builds the benchmark appends the initcode to the compiled runtime for CODECOPY and uses the same [constructor generator](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/scripts/inventory_boot.py) as Hence. Both forms use either normal ABI return encoding or a direct assembly RETURN (`raw`).
* The [Lithe 0.7.0 template](../../factory/AtomicFactory.lithe.in) targets Prague and runs on the same Cancun node. This implementation computes the return address before deferred CREATE using the standard library and a stored count of successful creations. A direct read of the registry for the return expression produced the previous entry before the deferred call. The extra counter write affects gas. We check the returned address against the actual CREATE destination, including a retry and a second creation.

## Controls

Every trial starts at the same snapshot without code or storage overrides. The factory is `0x5fbdb2315678afecb367f032d93f642f64180aa3`. For token `0xabcd`, `createExchange(address)` returns the first CREATE address `0xa16e02e87b7454126e5e10d957a927a7f5b5d2be`. In every measured trace, CREATE consumed 638,654 gas and the empty-returning `setup(address)` CALL consumed 44,496. Both are already inside the creation transaction. The runner checks the exact 3,209 input bytes, 3,190 output bytes, ordered child calls, targets, value, output, absence of logs, registry and initialized token and factory getters. Another caller attempts the duplicate.

Unbilled probes cover truncated calldata, dirty address words, unknown selector, nonzero value, zero address, valid trailing bytes and a second token. A reduced gas limit forces setup to exhaust gas after CREATE succeeds. The runner checks rollback of the factory nonce, registry, child code, nonce and setup slots before retry. Separate builds with deliberately invalid templates must also revert when CREATE returns empty code or setup succeeds with a 32-byte response. These are finite execution checks. This comparison provides no proof of equivalence on arbitrary histories.

## Fast state regression

Run the [ABI and state regression](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/test_atomic_equivalence.py) separately with the same pinned tools.

```sh
python3 -B bench/test_atomic_equivalence.py
```

The test rebuilds the two Hence linkers and the lowest-total solc and Solar profiles selected from [gas.tsv](gas.tsv). It checks both external builds against the recorded creation and runtime hashes. Lithe uses a different storage layout and is outside this storage comparison.

Each build gets 136 batched `eth_call` probes covering all short lengths and single-bit selector changes, then 71 mined calls from three senders. These include six creations with distinct keys, keys differing only in the high bit, arbitrary tails, dirty address bits, value, repeated calls and lookups. The same ABI model checks the outcome, output, logs and exact nested CREATE and setup calls for each implementation.

After deployment and every mined call, including reverts, the test checks the code, nonce, balance and all nonzero storage words of the registry and every deployed exchange against the expected layout. It uses `anvil_dumpState` because Anvil 1.4.4 can include a zero word in `eth_getProof`'s storage hash after a lookup on an absent key. The comparison excludes sender fees and execution gas. The corpus exercises a finite history on the pinned Market image.
