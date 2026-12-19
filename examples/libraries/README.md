# Formula library

[PoolMath.hence](PoolMath.hence) declares four pure methods. Each receives two `UInt`s through ABI `uint256,uint256`s and returns `uint256`s. A mathematical average of two maximum words is acceptable. For a negative difference, dividing by zero, or result outside the word range, the public method reverts with empty data.

```sh
python3 scripts/library.py examples/libraries/PoolMath.hence
python3 scripts/library.py examples/libraries/PoolMath.hence --check --controls
python3 bench/pool_math.py .work/PoolMath --check bench/results/pool_math/branch
```

The input for `scripts/library.py` and `scripts/formula.py` is an ASCII file up to 4096 bytes. The contract specifies pure methods with two different `UInt` parameters. Expressions allow parameters, decimal natural numbers, brackets, and `+ - * /` operations with normal priority. Comments and Lean commands are prohibited. Not every acceptable formula can compile the current optimizer.

[Parser Lean](../../Hence/DSL/BinarySource.lean) receives the original bytes as a list of numbers. In verification, the `Translation` proof links the exact list to the contract model. Even changing a space or translating a line will require a new certificate. For your own build, you can check this connection separately through `python3 scripts/verify.py examples/libraries/PoolMath.hence .work/PoolMath`. This mode compiles `Certificate.lean` from the package.

For someone else’s package, use `--check` with its own source and `--output path`. The builder recreates the certificate in a separate temporary directory and compares the files with the received ones. The Lean file from the received package is not started.

For linear method selection, the generator checks the length of the input and the payment once on an abstract method table. So the kernel does not have to disclose all the formulas when analyzing a short query. The `library.py --check` and `hence.py verify --peer-package` commands also recognize the previous format of this proof. The compiler regenerates it for byte comparison, and uses the current version with the same contract bytes, prices and ABI to verify the kernel.

## Two ways of using

- `creation.hex`, `runtime.hex`, and `abi.json` all have separate contracts. [Certified](../../Hence/Proof/LibraryABI.lean) relates the creation and behavior of each method to the source. The call allows for additional bytes at the end of the data. For any gas budget, including insufficient gas, the exact outcome is checked. `Certified.installed` transfers the result to a call frame with this code to a normal address outside the precompiles.
- Each `inline-name.hex` represents a fragment for embedding. At the top of the stack lie arguments in order of announcement. The method with `plain: true` has only one value. Others have a sign of error on top, a meaning on the bottom. With a non-zero sign, the value cannot be used. `Entry.formula` proves behavior for arbitrary allowable environment, memory, and stack remainder. Verification of the calling contract should justify the adequacy of stack space and the handling of the error. The price of the fragment does not include these actions.

The `meter.json` file contains the prices for creating, executing methods, and embedding. The price of the call frame excludes the costs of the transaction itself. A zero in `revertFrame` of the complete formula means no arithmetic failure. In late ABI, the incorrect input cost depends on the branch selected and is set in `routing.refusal`.

## Selection of method

The default mode `--branch` allocates one formula, defined at all inputs, to a separate branch. [Lean](../../Hence/Proof/LibraryBranch.lean) verifies the payment value, length, full selector and correct transition for arbitrary input bytes. When an incompatible set of formulas, the builder proceeds to one of the other options.

In `--fast` mode, for four compatible fragments, the generator looks for a shift or multiplier, after which the 48 mask gives different block addresses. The [Proof](../../Hence/Proof/LibraryHash.lean) limits many possible transitions and checks for full selectors. The code performs arithmetic until a general check. This is acceptable for pure formulas that do not have external effects. The remaining supported sets use sequential selection. It can be specified explicitly via `--standard` with a separate output directory.

[IR.Formula](../../Hence/IR/Formula.lean) expressions and images up to 255 bytes are supported. In the [comparison](../../bench/results/pool_math/README.md), the default option takes up 109 bytes, requires 76 867 gas to deploy, and wins over the best customization of competitors on all 48 successful calls. In 425 out of 440 failures, the result is more expensive by up to 49 gas. For comparison of placements, the `--fast` version with a lower price of `ratio` is saved below.

## Two clients of the same formula

`scripts/place.py` creates two contracts using the same public method. Signatures, types and expressions are taken from the library. In the first contract, computation is built in. The second checks the input, transmits the first 68 bytes to the library through `STATICCALL` and checks the outcome of the call. The address in the example refers to the first deployment on the test node.

```sh
python3 scripts/place.py examples/libraries/PoolMath.hence --method ratio \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --output .work/Ratio --controls
python3 scripts/place.py examples/libraries/PoolMath.hence --method ratio \
  --sender 0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266 --output .work/Ratio --check
python3 bench/placement.py .work/Ratio --check bench/results/placement.tsv
```

`--sender` and the initial `--nonce` (default 0) give `plan.json` with three consecutive CREATE addresses. First, the library is deployed, then the built-in and external clients are deployed. [Delivery.deploy](../../Hence/Proof/LibraryCreate.lean) links addresses, creation bytes, and the resulting code. [Ready.history](../../Hence/Proof/LibraryHistory.lean) checks for any finite sequence of calls to these three addresses, including various transactions, erroneous requests, and insufficient gas. The contents of the persistent storage are retained. Requires free addresses, valid creation transactions, and sufficient gas for each deployment. Calculation of fees with the sender and updating its nonce are related to the environment. For an already installed library, replace `--sender` with `--at 0x5fbdb2315678afecb367f032d93f642f64180aa3` and specify a separate output directory.

The `--check` plays the package from scratch. For a local certificate, `--verify` skips the generation and runs Lean with the resulting `Certificate.lean` file. These regimes are mutually exclusive. For someone else's package, use `--check`. The `--controls` key checks that the proof rejects changes in source, address, creation bytes, executable code, and prices.

[Paired.agree](../../Hence/Proof/LibraryPlacement.lean) connects the result of both calls to a single mathematical model if there is a validated code, sufficient depth, and gas with regard to forwarding. The built-in method does not generate an embedded call. The success of the external warms up the address of the library. When revert, warming is canceled, and the fact of the nested call is stored on the track. Fields `direct` and `linked` determine the behavior of gas shortages, ABI and depth exhaustion. If there is a different code at the specified address, the `linked` warranty does not apply.

`meter.json` shows prices inside the cold address frame. For `ratio`, 88 gas is obtained when embedded and 2843 for calling the library. When the address is heated, the second call costs 343 gas. [Table of measurements](../../bench/results/placement.tsv) separately shows transaction costs and access list price.
