# Reentrancy

While a method waits for a call to another contract, every entry to your contract reverts, views included. You allow exceptions by name. Only while your contract makes a static call, its views may still answer, with the state before that call.

* [Calls to other contracts](../../docs/core-language.md#calls-to-other-contracts), with the rules for `during`
* [What the theorem says](../../docs/trust.md#what-the-theorem-says) about code that runs before, between and during the calls

Do you still use alpha.3? [Its page](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/reentrancy-guide.md) stays with its source.
