# Several contracts in one proof

If one of the contracts that a method calls fails, the method reverts, and nothing remains of what it did before. If the other contracts have verified packages of their own, all packages are proved together.

* [Calls to other contracts](../../docs/core-language.md#calls-to-other-contracts), with `certified` and `--callee`
* [Exchange.hence](../../examples/core/Exchange.hence), an exchange that calls two verified tokens

Do you still use alpha.3? [Its page](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/docs/network.md) stays with its source.
