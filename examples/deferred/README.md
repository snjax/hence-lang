# When does the call revert?

Compare [Sum](Sum.hence) to [CheckedSum](../cells/CheckedSum.hence). In the first, the whole operation is written like this.

```text
external update(y: UInt) {
  let n = total + y
  total = n
  return n
}
```

In both contracts, `total` is initially zero. Its current value and input are represented in `uint256`. The sum is calculated above `UInt`. If it doesn’t fit in the ABI response, no variant will change the final state. There's a different moment of rejection.

* `CheckedSum` contains `require n <= 2^256 - 1`. When overflowing, the method will end with an empty `REVERT` before you even try to write.
* In `Sum`, when recording is prohibited, the frame stops with an exception. In a normal call, the code temporarily records the younger word, then reverts when overflowing. There is no external code call between recording and revert. Neither the result of the overflow nor the change in the log are saved.
* In [Mixed](Mixed.hence), the expression `let n = y + total / y` may not be defined. In `y = 0`, the failure will occur in `let`. In `y ≠ 0`, the order `Sum` is used to overflow the sum.

## What's testing the Lean

[Obligation](../../scripts/verify_cell.py) includes `Strict`. For a decoded input and sufficient budget, the stop type and output bytes match the mathematical model. [Equality of receipt](../../Hence/Proof/Cell/Deferred/Certified.lean) further determines the progress of execution for any calldata and budget, including gas shortages. [Convolution rule](../../Hence/DSL/Cell/Fold.lean) calculates the final state from the arguments of successful records. In both cases, this is the usual amount.

In the profile with verification after recording, put `P = SLOAD + inlineGas + C`. For compact `Sum` and `Mixed`, the constant `C` is equal to 82 and 95, respectively, for the general versions 73 and 86. After a successful `let`, `P` is spent before entering `SSTORE`, including stack preparation, without the cost of the recording itself. In a normal frame, `P + max(2301, SSTORE + tail)` is required to complete. If `tail = 26` is successful, `tail = 18` is overflowing. The 2301 threshold determines the admission to the record. In fact, `P + SSTORE + tail` is written off before returns.

## Testing for Anvil

```sh
lake build
python3 scripts/check_cells.py
python3 bench/toolchain.py
python3 bench/deferred.py
```

[Table 20 of calls](../../bench/results/deferred.tsv) shows the cost of a child frame with no transaction cost and no caller contract. The initial value before each failure is `M = 2^256 - 1`. Slot cold. 100 000 frame budget.

| A call | CALL | STATICCALL |
|---|---:|---:|
| Sum.update(1) | revert 5 115 | 100 000 exception |
| CheckedSum.update(1) | revert 2 210 | revert 2 210 |
| Mixed.update(M) | revert 5 148 | 100 000 exception |
| Mixed.update(0) | revert 2 230 | revert 2 230 |

After these calls, all three `read()`s return the `M`. At the first recording of `M` in zero slot `Sum` and `CheckedSum` consume 22 223 gas. Both runtimes are 69 bytes in size. Deploying each one costs 68 231 gas. For `Mixed`, the corresponding numbers are 22 256, 78, and 70 175.
