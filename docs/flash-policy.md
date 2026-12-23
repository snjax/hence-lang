# Flash loans and controlled reentrancy

In [FullFlash.hence](../examples/flash/FullFlash.hence), the borrower pays back principal and fees in two installments within one `onFlash` call. The lender declares who may enter `repay` and when.

```hence
callback flash.repay(amount: UInt) {
  require call asset.transferFrom(msg.sender, lender, amount)
  return true
}

external loan(borrower: Borrower, amount: UInt) {
  require amount > 0
  let fee = 1 + amount / 1000
  let cash: UInt = call asset.balanceOf(lender)
  require amount <= cash
  require call asset.transfer(borrower, amount)
  require call borrower.onFlash(amount, fee) during flash
  let received: UInt = call asset.balanceOf(lender)
  require received >= cash + fee else Underpaid(received, cash + fee)
  fees += fee
  emit Settled(borrower, amount, fee)
  return fee
}
```

`flash` names a phase. The public ABI remains `repay(uint256)`. Only the call marked `during flash` opens the phase, and only its direct callee receives permission. The [Lean version](../Hence/DSL/Contracts/Flash.lean) uses `phased contract`.

| Lender phase | Allowed entry points |
| --- | --- |
| Between loans | `feesPaid`, non-static `loan` |
| Loan preparation, token calls and settlement | None |
| Inside `borrower.onFlash` | Only a non-static `repay` from this borrower |

Before `repay` calls the token it closes the phase again. A successful payment restores the borrower's permission. Both `CALL` and `STATICCALL` to `feesPaid` are blocked throughout the loan.

## Trace a loan of 3,000

The example gives the lender 4,000 tokens and the borrower 7. The borrower has authorized the lender to collect up to 5,005. A loan of 3,000 costs `1 + 3000 / 1000 = 4`.

| Step | Lender | Borrower | Accrued fees |
|---|---:|---:|---:|
| Before the loan | 4,000 | 7 | 0 |
| Transfer to borrower | 1,000 | 3,007 | 0 |
| `repay(3000)` | 4,000 | 7 | 0 |
| `repay(4)` | 4,004 | 3 | 0 |
| Settle | 4,004 | 3 | 4 |

Suppose a borrower returns `true` after the first installment and sends nothing else. The closing balance check fails with `Underpaid(4000, 4004)`. The whole loan reverts. The lender's lock protects its own entry points. The token can still expose intermediate balances.

## Check the example

This specialized certificate uses the [source archive](../) and Python 3.11+.

```sh
python3 scripts/test_flash_source.py
python3 scripts/land_flash.py examples/flash/FullFlash.hence --out .work/FlashChecked
```

The [test](../scripts/test_flash_source.py) checks the source and rejects altered declarations. The full certificate connects the source, phase, creation bytes and runtime bytes. This alpha supports the payment handler and fee formula shown here. A different loan protocol needs a new conformance proof.

To replay the source certificate and exercise the same images on a private Cancun chain, run the following commands from the repository root on Linux x86-64.

```sh
python3 bench/toolchain.py --only anvil
python3 scripts/test_land_flash.py --full --anvil
```

The [callback test](../bench/flash_window.py) deploys the three contracts with `CREATE` and replays the declared history. It then installs separate test clients that try a nested loan, both forms of fee read, a static payment and a payment through an intermediary. A caller reads the fees immediately after each loan in the **same transaction**. This tests whether the lock clears on success and on rollback, before the EVM resets transient storage. Omitting `--full` runs the EVM checks without replaying the certificate.

## What the proof covers

* **Entry.** [PolicySpec](../Hence/Flash/Policy.lean) checks the phase table for arbitrary calldata, sender, static flag, gas and lock word. Forbidden entries revert with empty data, preserve the journal and make no calls. The check needs only the borrower's ABI.
* **Callbacks.** The [phase checker](../Hence/DSL/Callback.lean) requires one opening call and one handler per phase. The handler can require one successful call to a certified dependency. It cannot access lender fields, branch, emit events or reopen the phase.
* **Storage and calldata.** [WindowSpec](../scripts/FlashWindow.lean.in) checks nested entries, including branches that revert. Only persistent slot 0, the fee balance, may change during a loan. At equal entry gas, appending bytes to a decoded request leaves the result, nested observations and remaining gas unchanged. Transaction calldata costs are separate.
* **Repayment.** The end-to-end proof uses the supplied token and `FlashClient`. Applying the [external loan theorem](../Hence/Flash/Implements.lean) to a different borrower requires [additional assumptions](../Hence/Flash/Borrower.lean).
