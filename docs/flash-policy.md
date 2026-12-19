# Flash loans and controlled reentrancy

In [FullFlash.hence](../examples/flash/FullFlash.hence), the borrower pays back principal and fees in two installments within one `onFlash` call. The lender declares who may enter `repay` and when.

```text
callback flash.repay(amount: Nat) {
  require call asset.transferFrom(msg.sender, lender, amount)
  return true
}

external loan(borrower: Borrower, amount: Nat) {
  require amount > 0
  let fee = 1 + amount / 1000
  let cash: Nat = call asset.balanceOf(lender)
  require amount <= cash
  require call asset.transfer(borrower, amount)
  require call borrower.onFlash(amount, fee) during flash
  let received: Nat = call asset.balanceOf(lender)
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

Transient slot 0 of the lender encodes the phase. Zero means idle. A nonzero address identifies the authorized borrower. Values at or above `2^160` block all entry. Before `repay` calls the token it blocks entry again. A successful payment restores the borrower's permission. The lender checks the closing balance even when the borrower returns `true`. Both `CALL` and `STATICCALL` to `feesPaid` are blocked throughout the loan.

## What the verifier checks

The [declaration checker](../Hence/DSL/Callback.lean) requires exactly one opening call site and one handler per phase. A handler can require one successful call to a certified dependency with the phase closed. It cannot write lender state, read lender fields even in payment arguments, branch on conditions, emit events or reopen a phase. This profile fixes the token target and payment arguments as shown above.

[PolicySpec](../Hence/Flash/Policy.lean) checks the table against bytecode for arbitrary calldata, sender, static flag, gas and lock word. A forbidden entry reverts with empty data, leaves the journal unchanged and makes no child calls. [WindowSpec](../scripts/FlashWindow.lean.in) extends the restriction to nested calls in completed model histories, including branches that later revert.

The entry guarantee depends on the current lock word and needs only the borrower's ABI. The end-to-end repayment proof uses the supplied token and `FlashClient`. For a different borrower, the [external loan theorem](../Hence/Flash/Implements.lean) requires additional behavioral assumptions. The lender's lock cannot hide other contracts' data, including balances exposed by the token.

The verifier checks method bodies as well as entry. `Contract.admits` alone cannot establish authorization. The full source certificate links the `.hence` file bytes to both contracts, the phase and the exact creation and runtime bytes. Changes to this loan protocol require a new conformance check.

```sh
python3 scripts/test_flash_source.py
python3 scripts/land_flash.py examples/flash/FullFlash.hence --out .work/FlashChecked
```

See the [flash example](../examples/flash/create.md) for additional checks and Anvil scenarios.

## Trailing bytes in calldata

For any decoded lender request, `Hence.Flash.tails` proves that appending arbitrary bytes leaves `World.Execution.run` unchanged at the same entry gas. Equality covers state, nested observations, return data and remaining gas, including phase rejection and static calls. It excludes intrinsic transaction costs. For `loan`, the checker also verifies the loop back edge. Its search depth places no bound on runtime iterations. The obligation appears in `WindowSpec.suffix` and the JSON certificate.

## Lender storage

FullFlash includes three `WindowSpec` properties. For accepted calls, `feesFrame` preserves the entire `ledger` and `repayFrame` preserves all persistent lender slots under the token certificate's assumptions. For any supported execution, `loanFrame` preserves every persistent lender slot except slot 0, which holds accrued fees. This last guarantee covers arbitrary gas, reverts and reentry without assumptions about borrower code. [WriteSet](../Hence/World/WriteSet.lean) checks reachable write addresses throughout the call tree. The root frame must execute the lender's own code. Verifying settlement with an external borrower still requires [`Loan.Supported`](../Hence/Flash/Borrower.lean).
