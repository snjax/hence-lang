# Flash: A loan with two callbacks

Start with [lender](../DSL/Contracts/Flash.lean), [borrower](ClientSpec.lean) and [cross-cutting](GrantDemo.lean). In `Demo.scenario`, three contracts are created from scratch. [Anvil.scenario](AnvilHistory.lean) repeats all the way for the borrower's address calculated from the sender's address and nonce 2. The borrower himself approves the debit of the 31 token in the constructor. After two ERC-20 transfers, the lender has 100 tokens, the borrower has 5. The bet is set by the function `fee(n) = 1 + n / 1000` with integer division.

| Request. | What happened? | Balance sheets of lender and borrower | The remainder of allowance | Accumulated fees |
|---|---|---:|---:|---:|
| `loan(20,31)` | 31 returns successful, fee debits rejected, entire operation rolled back | 100 and 5 | 31 | 0 |
| `loan(20,10)` | 10 and 1 are back. | 101 and 4 | 20 | 1 |
| `loan(20,19)` | 19 and 1 are back. | 102 and 3 | 0 | 2 |
| `loan(20,1)` | First debit rejected, entire operation rolled back | 102 and 3 | 0 | 2 |

In both versions, the lender is located at 256, ERC-20 token at 30. In the table, the borrower has the address 20, selected by default in `Demo.scenario`. In the example, the sender 42 receives the `10^24` issue and funds both parties. [Demo.separate](GrantSetup.lean) verifies the stored keys of three balances and one allowance. For a general profile, a similar separation of tracked keys is required. The statement that there are no Keccak collisions for all addresses is not required anywhere.

## Two borrower designers

Both return the same [122 byte](ClientCode.lean). The table shows the cost of successful creation in Cancun with zero ETH and an empty access list. It includes the cost of transaction, execution and code placement.

| Image | Bytes init/runtime | gas | Proof |
|---|---:|---:|---|
| Lender | 473 / 455 | 151683 | [deployment](Deployment.lean) |
| token | 806 / 709 | 231713 | [Token.Creation.ready](../Token/Deployment.lean), [Demo.funded](GrantSetup.lean) |
| Ordinary borrower `Client.init` | 139 / 122 | 79641 | [Client.deployment](Deployment.lean) |
| Borrower with `Grant.init` Permit | 174 / 122 | 107019 | [Grant.bootstrap](GrantBoot.lean) |

The lender has one block for both `balanceOf` calls. In the first return, `MSIZE` is equal to 128 bytes, in the second - 192. [Funding](Funding.lean) and [Allowance](Resolution.lean) prove the choice of continuation for both memory states. The `Underpaid` error uses the amount already recorded in memory. Compared to the previous way in 480 bytes, the reduction by 25 bytes saves 5390 gas when created. A successful loan in [measurement](../../bench/Flash.md) became more expensive on 56 gas. For a series of successful loans, the initial savings are exhausted on the 97th call.

**Ordinary delivery** leaves allowance at zero. [Creation.noLoans](Creation.lean) proves the absence of successful loans after such a start for any series of inputs to these two contracts without changing the token from the outside. On a successful path, [test-board](../../bench/flash.py) pre-launches a separate `approve` assistant at 20, then sets the client code. This is a check of execution from the prepared state. The 79641 price excludes the creation of a permit.

**Permitted delivery** executes [literal](GrantCode.lean). Its only subsidiary, `CALL`, transfers 30000 of gas to the 30 token for `approve(256,31)`. The success and word `true` of a specific token, the `Approval(20,256,31)` log, the allowance record and the code return are verified. [Grant.Certificate](GrantBoot.lean) associates the local state with `FlashClient.initializes` and the external effect with [Token.admits](Grant.lean). The `FlashClient`’s own declaration does not contain this additional constructor action.

For this option, a successful launch with fresh zero allowance, cold token and slot, depth 0 and 60000 execution budget has been proven. The proof sets the 115736 transaction limit. From it, 55736 goes to the base cost, 26883 to execute, 24400 to place, remains 8717. This is a sufficient limit for a verified launch. Gas shortages, arbitrary init contexts, or token code replacements are outside the scope of this theorem.

[Grant.launch](GrantBoot.lean) is parameterized by the address of the borrower. The address must be non-zero, different from the lender and token, and lie outside the Cancun precompile range. Separate storage keys, creation funds and a cold token address are required. [Anvil.deployment](GrantAddress.lean) calculates the borrower's address by [rule CREATE](https://github.com/ethereum/execution-specs/blob/master/src/ethereum/forks/cancun/utils/address.py) and [RLP](https://ethereum.org/developers/docs/data-structures-and-encoding/rlp/) for the specific sender and nonce 2. Lean checks the placement at this address, the log, gas and the corresponding slot permission. [Anvil.protectedDeployment](GrantIsolation.lean) proves the revert of any direct entry into the borrower in the initial state and compliance with the admission rules throughout the subsequent history, if the execution is supported by the EVM model. [Anvil.history](AnvilHistory.lean) verifies the amounts of loans, fees, balances and deposits in an arbitrary order after both transfers.

The borrower's code does not contain his address. [ClientSite](ClientSite.lean) specifies the selected address for proof, starting with phase setting and ending with fees. The transfer scenario additionally uses [Demo.Funder](GrantSetup.lean) to verify the sender and place the token cells. For `Anvil.scenario`, these are two local constants that do not change the choice of addresses when importing a module. `Anvil.Replay.final` reads the balance and allowance directly to `third sender`, and `Anvil.future` proves the preservation of the final residues after any allowable continuation.

For the first two contracts, the addresses are set by the environment. Correctness of the transaction shell, free addresses and initial nonce of the sender are assumed. [Grant.constructor](GrantRun.lean) executes initcode in a temporary place for code with an index of 0 and an owner equal to the new address. Prior to the publication of the code, the public address of the borrower is empty. The script uses only a proven token that this time code does not observe.

## What is guaranteed in case of calls

[Implements](Implements.lean) contains checks of both conventional constructors and methods. [Entry](Entry.lean) covers arbitrary calldata, sender, static mode and gas when the code is installed. The success of a lender requires exactly one [method](Admission.lean). Client success requires an `onFlash` selector, at least 68 bytes, zero ETH, sender 256, write permission, and an active phase with the borrower's address. In the original profile, it's 20. Calldata's tail is acceptable. In `loan`, the highest bits are checked at the address.

- At zero lock, `feesPaid` and `loan` are available. Only the reading method is available from the static frame.
- At `onFlash`, the lender's transient-slot 0 has the borrower's address written down. `repay` is allowed from that address. While the token is being called, the `2^160` value blocks all inputs.
- The client tries to read `feesPaid` through `STATICCALL`. [Proof of execution](ClientProbe.lean) fixes a failure. [DSL client](ClientSpec.lean) records two successful payments.
- For [profile](Profile.lean) with specific bytes of the borrower and the token, [Client.certified](Certified.lean) gives either a revert or a verified result for any gas. If successful, both payments are known, the fee in response, three `Transfer` and one `Settled`, the balance values and the lock reset. Revert restores the frame state log. The general revert theorem does not define a single cause or the same bytes of error.
- For another borrower, [externalLoan](Implements.lean) requires [Loan.Supported](Borrower.lean). The subsidiary execution should be covered by the model of the machine, with its success, the lender code is saved, with the accepted answer, the lender counter and the presentation of the token are saved. No repayment of the debt is expected. The lender reads the balance again. The warranty of a specific client is not transferred to an arbitrary external code.

[Client.success_iff](Live.lean) sets the success condition for an acceptable `loan` with a reserve of three call levels and at least 165000 gas in the frame. A positive amount is needed within the balance of the lender, the client’s funds for the fee, allowance for the amount and fee, as well as the feasibility of a new fee counter. This is a sufficient budget without a base transaction price. For [onFlash](ClientLive.lean), the 88000 boundary, for [repay](RepayLive.lean) 39000, with the appropriate assumptions of successful translations and depth.

## Sequences

The [history](History.lean) and [physicalHistory](Totals.lean) run from `Linked` for any [Invocation](../World/Series.lean) end list. Direct inputs to the lender and the client are allowed, including rejection, reading, and continuations in a single transaction. The authorized loan request must indicate the address of the client from `ClientSite`. Arbitrary external changes to the token between requests are not included in this theorem. In [Demo.setup](GrantSetup.lean), the two initial token transfers are proven separately and then included in a single series.

For the amount of successful loans `N` and the amount of their fees `F`, the physical balance of the lender increases by `F`, the balance of the client decreases by `F`, the counter increases by `F`. The final allowance is reduced by `N + F`, unlimited is retained. After each call, the condition is again agreed and the lock is removed. [Demo.future](GrantDemo.lean) proves zero subsequent debits in this profile after the limit has been exhausted.

## What you can see when you put in calls

[watchSeries](../World/ExecutionHistory.lean) follows each general performer instruction and each child frame input. A log at the entry and the result of a specific call are available for verification. `WatchedSeries.receipt` restores the full list of observations in the original order, including replays and child calls within rolled-back transactions.

[LenderGuard.series](Isolation.lean) checks the admission of 256 lender regardless of the address and sale of the client. To install a verified client at a random address, [guardedSeries](Isolation.lean) also links a successful client entry to the transmitted `onFlash` method, the 256 sender, and an active lock to the current frame state owner address. This takes into account the difference between the owner and the address of the code when delegated.

[isolatedSeries](Isolation.lean) specializes this verification for 256 lender and 20 client. With a non-zero lock, `Isolated.hidden` prohibits static inputs, reading `feesPaid`, new loans, and calls from another address. The forbidden entry leaves the log unchanged, returns empty data and does not create child calls. The recognized request for an active lock can only be `repay` from the selected address. `repaymentOnly` relates this rule to `Phase.Permits` [`callback flash.repay`](../../docs/flash-policy.md). The value of the `2^160` lock closes all entry points. These claims refer to the condition of the lock at the actual entry. They do not claim that the code of an arbitrary third-party contract always displays its own lock on time or hides its data.

[protectedHistory](Isolation.lean) also guarantees the existence of execution and the preservation of `Linked` for a supported sequence. [Demo.protectedScenario](GrantIsolation.lean) includes the initial issuance of permission at creation, both transfers, four loans, and any allowable continuation. [Demo.Scenario.guarded](GrantIsolation.lean) allows you to check nested calls for each of the six results, including reverts of the first and fourth loan.

## How to repeat

From the root of the repository, you can run only Lean or additionally check bytes on local Anvil. The last two commands require booth tools for Linux x86-64.

```sh
lake build Hence.Flash.AnvilHistory
python3 bench/toolchain.py
python3 bench/flash_grant.py
```

[Script](../../bench/flash_grant.py) receives from Lean six images and six execution frames `Anvil.script`. Before sending, the script checks the calldata, addresses, call mode and zero ETH sum. To the frame budget in 34500 gas for transfer and 165000 gas for loan, it adds the input cost and the transaction base cost. Both runs create a lender and token with ordinary transactions. Then, on the stand, their code and launch slot release are placed at fixed addresses 256 and 30. The sender is a local Anvil account. After preparation, the script checks two transfers, four real loan transactions, enclosed calls, logs, and status after each loan.

1. In the first run, Anvil creates a borrower at the calculated address. Permission is given by the constructor. The full cost of 107019 creation is checked. The address of the borrower `0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0` is the same as the result `Anvil.address`. [Anvil.Replay](AnvilHistory.lean) contains the actual slots states after both transfers and each of the four loans.
2. In the second run, `debug_traceCall` simulates an initcode frame at 20 by temporarily redefining the code only in that request. The script verifies a single change in the token storage and installs the code received from the slot track and the returned code. In this simulation, only 26883 execution is measured. In calldata, after the first transfer, the borrower’s address is replaced by 20. For this second run `CREATE` of the borrower in the node is not performed.

The stand reproduces the boundary cases and checks for a match with Cancun. Generalizing all inputs within the specified conditions gives Lean.
