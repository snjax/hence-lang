# Flash loans

While a contract waits for a call that can change something, nobody can enter it. Name the methods that may run during this call: `call receiver.onLoan(n) during (repay)`.

* [Calls to other contracts](../../docs/core-language.md#calls-to-other-contracts), with the rules for `during`
* [Lender.hence](../../examples/core/Lender.hence), a loan that can be repaid only while it is open

Do you still use alpha.3? [Its page](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/flash-policy.md) stays with its source.
