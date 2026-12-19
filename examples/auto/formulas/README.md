# Formulas in contracts

In [Pair](Pair.hence), one quote is used for both-way exchanges and pre-calculation, and only the order of the reserves in the arguments changes.

```
const net = 997
formula product() = x * y
formula weighted(amount: UInt) = amount * net
formula quote(input: UInt, output: UInt, amount: UInt) =
  weighted(amount) * output / (input * 1000 + weighted(amount))
```

`formula` gives the expression `UInt` type. The formula can use `UInt` parameters, declared constants, state fields, and other formulas. Inside, brackets and operations `+`, `-`, `*`, `/` are permissible. The division is rounded down. Subtraction with negative result and division by zero are treated in the same way as in the expression written directly in the method.

The formula can be invoked in arithmetic, condition, definition `let`, invariant, or return value. The fields are read in the input state of the expression in which the call is placed. In invariant `5000000000000 <= product()`, the production of reserves for each test state is checked. In [Seats](Seats.hence), the value of `seats(groups)` is calculated only within the selected branch of `book`. The `reserve(seats(groups))` call transmits the result immediately to the transition. In `cancel`, the same result has the local name `count`. Both records are dispensed with no separate storage space.

The transition can be induced with any expression of the desired type. The `storage UInt` still needs a separate named slot. If the transition does not read one of the numerical arguments, the test of its certainty remains. For example, a call from `n / d` at zero `d` interrupts the action even if the result of the division is no longer used. At DSL, expressions can be transmitted to ABI calls, such as `call token.send(msg.sender, seats(n))`. Support for external calls in bytecode depends on the selected compiler.

The Lean parser reveals formulas before checking the common contract tree. Parameters are set at the same time in position. The local name of the calling method cannot accidentally enter the body of the formula. The formula does not create an ABI method or a field. Each definition and call after disclosure is limited to 1024 expression nodes. Allowed up to 16 parameters. All parameters must be involved in the calculation, otherwise an error in the argument could be missed in the disclosure. Recursion is prohibited.

For each file, there is a separate total limit of 131 072 parser work units. It takes into account nodes of expressions when they are re-substituted, processing instructions and disclosing transitions, including empty ones. The size of the folded constant is limited to 20 480 bits. Both limitations apply to the analysis of the text. The numbers in the mathematical model remain `UInt`.

The Pair example only models the calculation and accounting of reserves. It does not accept or send tokens. The example proves the stated reserve limits and the lower limit of the work. For a full pool model, more rules for transferring assets and accounting for shares will be required.

## Verification

From the root of the repository, collect the certificate in the new directory and then separately check it against the original file.

```sh
python3 scripts/hence.py build examples/auto/formulas/Pair.hence .work/Pair --engine auto
python3 scripts/hence.py verify examples/auto/formulas/Pair.hence .work/Pair
python3 scripts/test_auto_formulas.py --linked --gas
```

Without flags, the test checks parsing, matching ABI, placing fields and both bytecode images with the option where the author disclosed the formula manually. Even if the images match, the file substitution in the certificate is rejected. With `--linked`, the test further reproduces certificates via Lean and checks for modified formulas. With `--gas`, it sends transactions to local Anvil and checks status, result, and return data after each call.

## Properties of sequence of exchanges

To confirm that the product of reserves never decreases, a single check of the lower bound is not enough, for example, a drop from 6 trillion to 5 trillion fits into this boundary.

```sh
python3 scripts/hence.py prove examples/auto/formulas/Pair.hence --nondecreasing 'product()'
python3 scripts/hence.py prove examples/auto/formulas/Pair.hence --nondecreasing 'product()' --package .work/Pair
```

The first command checks all model transitions, including failures. The second transfers the result to the verified bytecode from the package. For any finite sequence of calls from the correct state with invariants executed, the final product is not less than the initial product. The input and gas are arbitrary. Between calls, the values of the contract fields must be maintained. Each environment must be acceptable according to the EVM model.

The `--history` flag of the `scripts/test_auto_formulas.py` checks this property on the newly assembled Pair package.
