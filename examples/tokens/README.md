# Fixed-supply ERC-20

[OpenToken.hence](OpenToken.hence) specifies the entire contract in a single file. In the header, `implements TokenABI` checks the interface of nine methods and specifies the types of events and errors. Public methods are labeled `external`. Internal `transition move` describes the common transition for `transfer` and `transferFrom`.

```lean
transition move(src: Account, dst: Account, value: UInt) {
  require dst != zero else ERC20InvalidReceiver(dst)
  let available = src.balance
  require available >= value else ERC20InsufficientBalance(src, available, value)
  src.balance = ?
  dst.balance += value
  emit Transfer(src, dst, value)
}
```

`let` indicates the value when entering the method. `?` leaves a change in the sender balance for output from invariant `sum(Account.balance) = supply`. When transferred to the same account, the balance is maintained. In `transfer`, the sender is derived from `Account(msg.sender)`. `transferFrom` checks the owner's allowance for the caller and subtracts the amount from any finite allowance. Unlimited approval stays unchanged.

[StableB.hence](StableB.hence) shows a shortened form with four parameters of the library contract.

```lean
contract StableB is FixedToken {
  name = "Stable B"
  symbol = "STB"
  decimals = 6
  supply = 10^24
}
```

`supply` is measured in minimum units. The `decimals` parameter affects the display of the amount. Here, when released, the creator is assigned 10²⁴ minimum units, that is, 10¹⁸ whole tokens. Both forms pass through the [parser](../../Hence/DSL/TokenSource.lean). For a full contract, he builds a tree of announced operations, for a shortened form, he opens [library-definition](../../Hence/DSL/TokenSource/Model.lean). In [testament](../../tests/TokenSource.lean), Lean checks the match of the library model with [source-token](../../Hence/DSL/Examples/Token.lean) in its parameters.

## Assembly

Do it from the root of the project. You need Python 3.11+ and Lean with Lake from `lean-toolchain`.

```sh
python3 scripts/fixed.py examples/tokens/OpenToken.hence
python3 scripts/verify_fixed.py examples/tokens/OpenToken.hence .work/FixedOpenToken
```

For example, with Stable, run the same cycle with a pool check flag.

```sh
python3 scripts/fixed.py examples/tokens/StableB.hence --stable
python3 scripts/verify_fixed.py examples/tokens/StableB.hence .work/FixedStableB
```

`fixed.py` assembles a separate Lake package, checks the axioms of the final theorems, and runs `leanchecker` for all its modules. A successful launch leaves a package directory, such as `.work/FixedOpenToken/`, with `creation.hex`, `runtime.hex`, `abi.json`, `manifest.json` files and proof sources. The manifest contains SHA-256 of the source file and both byte sequences. For another directory, specify `--output`. If there is a previous build, the program compares the results. For mandatory reproducibility checks, add `--check`.

The `verify_fixed.py` command checks the **token** from scratch. It uses a local library and a separate declaration. First, Lean computes it ABI, then JSON and the proof for two byte literals from the disk are checked. The command does not run the token compiler, ignores the manifest, Lake configuration, package entry point, and cache. It reassembles the token proof modules and repeats their verification. Both programs read `.hence` as data. Lean receives a list of bytes without executing commands from that file. Separately presented, `.lean` proof modules are still compiled, so someone else’s packages need an isolated environment.

[Silver.hence](Silver.hence) shows a different emission size, zero decimal places, and short strings. A pool flag is not required for such a token.

```sh
python3 scripts/fixed.py examples/tokens/Silver.hence
python3 scripts/verify_fixed.py examples/tokens/Silver.hence .work/FixedSilver
```

## What's established

Theorem `Hence.Request.OpenToken.delivered` contains two statements. The first, `TokenSource.Translation`, links the full source file to the model. Lean checks the successful parsing and matching of the model with the one for which the certificate was issued. Even a line translation changes the original file and requires a new package. The second, [`Token.Fixed.Conforms`](../../Hence/Token/Fixed.lean), connects the resulting specification with precise creation and execution bytes. It covers installation under different gas budgets, execution of all nine methods, processing of arbitrary input bytes, read mode, failures, ABI responses and events. Calling requires an achievable DSL state, correct representation of the cells of interest, and separation of storage addresses when writing. Global injection of Keccak is not expected.

With `--stable`, the build further tests the `Hence.Stable.Creation.checkedStableB` theorem for setting a pool and three tokens with 18/6/6 accuracy. Assets B and C receive the same code and different states. [preconditions checked with](../../Hence/Stable/Scope.lean) is used about creators, deployment gas, call targets, and computable key sharing validation for a given history. The common pool interface retains accurate balances, allowances, and emissions. The exact metadata response of each profile is verified in the token certificate. To re-check the composition, perform `python3 scripts/fixed.py examples/tokens/StableB.hence --stable --check`.

## Profile boundaries

* The input file is limited to 4096 bytes of ASCII. Use the form and order of the ads from the corresponding example. Local variables, arguments, and internal transitions can be renamed. For example, write `value <= available` instead of `available >= value`. The compiler requires equality of the operation tree of the verified implementation after name allowance and transition disclosure. For fees from transfers or changes in the order of inspections, another certificate will be required.
* Choose an unused contract name in the library namespace. Start with an uppercase Latin letter and use only Latin letters, digits and underscores.
* `name` takes 1–12 characters from Latin letters, numbers, space, dot, hyphen, and underline. `symbol` contains 1–3 Latin letters or numbers. `decimals` is in the 0–255 range.
* A decimal number or degree of `10^24` is permissible for emission. In abbreviated form, the base can contain up to 25 digits, an indicator up to 2 digits. The result is strictly between zero and 2⁸⁰. Integration with the current Stable requires 10²⁴ and 6 characters.
* The fixed width of PUSH stores the transition addresses. The compiler specializes existing proofs for new constants and installation price. This gives the same code sizes for short and long values. For smaller constants, PUSH can still be shortened. Verification of each package reassembles specialized modules. Changing the transitions themselves will require an expansion of the profile.

## Tests

```sh
python3 scripts/test_fixed.py --sources
python3 scripts/test_fixed.py --negative .work/FixedStableB
python3 bench/toolchain.py
python3 bench/fixed_token.py .work/FixedStableB
python3 bench/fixed_token.py .work/FixedSilver --token-only
```

The first test compares the original bytes, checks the boundaries, and rejects the modified translation and extraneous commands in the declaration. The second requires revert when replacing any of the two images, emission, number of decimal places, space characters and ABI. For the local integration test, [stand-up](../../bench/README.md) is required. This launch is derived from a basic gas comparison. On the Anvil Cancun, StableB creation takes 231 665 gas, 806 byte creation code, runtime 709 bytes. Silver's creation takes up 231 449 gas. For each token, an 91 scenario is executed. The `--token-only` flag is suitable for 1000 emissions of minimum units, as the test series performs multiple fixed-sum transfers. To check the pool, the stand executes three constructors and transfers their code and accrued balance to the addresses 30, 40, 50, fixed in the specification. It checks the accuracy through `decimals()` and gas cost of the entire Stable series with a test run on the three original tokens.

<a id="proxy"></a>
## Update ERC-20

For [OpenToken](OpenToken.hence) and [OpenTwo](OpenTwo.hence), two implementations and a proxy can be assembled. Specify the sender of the first CREATE and its initial nonce. By default, nonce is zero, the sender receives the right to a single `upgrade()` call. The `--nonce` and `--admin` parameters are the same for both teams.

```sh
sender=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
python3 scripts/token_proxy.py examples/tokens/OpenToken.hence examples/tokens/OpenTwo.hence --sender "$sender" -o .work/DirectTokenProxy
python3 scripts/verify_token_proxy.py examples/tokens/OpenToken.hence examples/tokens/OpenTwo.hence --sender "$sender" .work/DirectTokenProxy
```

The first command creates the package. The second restores the statement from the source and six byte arrays, compares ABI, placement plan and proof templates. It collects trusted local templates in a new directory, calls `lean --trust=0` and `leanchecker`, and requires each of the nine swaps to change the certificate type. Verification does not run the code from the transmitted package.

[Certificate](../../Hence/Token/ProxyCertificate.lean) connects three creations and an arbitrary finite history of direct proxy calls. Addresses before placement should be free. Emission is the only one, both implementations start with empty storage. Balances and permissions are saved when switching. Implementation addresses are fixed. It is permissible to change the name and symbol while maintaining emission and accuracy. [Slot conditions](../../Hence/Token/ProxyScope.lean) is checked for affected keys and additional observed cells. Histories with arbitrary code substitution from the outside are beyond the scope of this proof.

```sh
python3 scripts/check_linked.py --linked --only TokenProxy --anvil
python3 bench/token_proxy_compare.py --offline
```

[Comparison](../../bench/TokenProxy.md) separately considers the cost of all three creations, successful requests and failures.
