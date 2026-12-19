# Fixed-supply ERC-20 experiment

The [OpenZeppelin Contracts 5.4.0](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/v5.4.0/contracts/token/ERC20/ERC20.sol) reference is taken together with the MIT dependencies and license. Copies in `vendor/` are verified by `vendor.sha256`. In `Reference.sol`, the constructor produces 10²⁴ minimum units to the creator. Formal Token, FMT symbol, 18 accuracy. The public interface includes nine methods, two events, and six [ERC‑6093](https://eips.ethereum.org/EIPS/eip-6093) errors. In terms of `bool` return, infinite limit, and events at `transferFrom`, the comparison is made to a specific OpenZeppelin release that refines the behavior of [ERC‑20](https://eips.ethereum.org/EIPS/eip-20).

## Launch

From the `experiment/erc20` catalog with Python 3.10+, solc 0.8.34 and Anvil 1.8.1 run

```sh
python3 -B run.py
```

`~/.svm/0.8.34/solc-0.8.34` is the default. `SOLC` is the variable that sets the other path to the same version. The script runs its own Anvil on a free local port and ends it. External RPC and Python packages are not required.

Settings come from `../generated/erc20.json` or `DEFAULT` to `build.py` when the file is not available. Scenarios are designed for the above emissions. To experiment with an error, it is enough to change `typedBalance` to `false` in a configuration or execute `python3 -B run.py --balance-error empty`. A normal launch will return the choice from the configuration.

## Measurements

The amounts in the table correspond to transactions from `results.json`. For each build, the same original network image has been restored. Gas is taken from `receipt.gasUsed` with base transaction value and returns. Reading in this table was also performed by transactions.

| Chance. | OpenZeppelin | Yul | Yul with an empty failure with a lack of balance |
|---|---:|---:|---:|
| 32 Successful Call | 1 017 602 | 973 952 | 973 760 |
| Five routine operations | 224 551 | 223 757 | 223 709 |
| Translation to a new address | 51 141 | 50 932 | 50 920 |
| Transfer to empty account | 34 041 | 33 832 | 33 820 |
| Translation to yourself | 26 441 | 25 839 | 25 827 |
| Zero translation | 28 417 | 23 577 | 23 565 |
| `transferFrom` partial flow rate | 56 859 | 56 584 | 56 572 |
| Failure to balance a shortage | 24 291 | 24 117 | 24 076 |
| Revert for empty input data | 21 050 | 21 226 | 21 226 |
| Deployment | 670 782 | 268 403 | 263 859 |
| Code size after deployment in bytes | 2 377 | 879 | 858 |

Normal transactions include two transfers to different accounts, `approve` and two `transferFrom` with finite and infinite allowance. Here, the savings are 0.35%. Of the difference of 43 650 gas on all successful calls, five zero transfers account for 31 267. The composition of the calls significantly affects the result.

Anvil reports Cancun mode. Control transfers to the usual address with data `0x`, `0x00`, `0xff` gave 21 000, 21 010 and 21 040 gas. These values match with the lower limit of [EIP‑7623](https://eips.ethereum.org/EIPS/eip-7623). For short failures, there may be a dependency on Anvil. The initial reading is stored in `controlGasEOA`.

## Search and verification

- Ranking minimizes the amount of gas 32 successful calls, then the cost of deployment. Reverts are accounted for separately. In the OpenZeppelin grid, regular compilation and viaIR with 200, 10 000 and 1 000 000 runs are tested. Selected viaIR at 1 000 000. The cheapest viaIR deployment option at 200 runs cost 481 142 gas and took 1 489 bytes.
- The first `Candidate.sol` candidate uses an inline assembly. The winner was a separate `Candidate.yul` with 10 000 runs. The generator substitutes `Candidate.yul.in` parameters from Lean, selectors and hashes from ABI standard. In the winning version, the zero memory word is reused when calculating the second balance key. Direct branching and changing runs to 200 did not improve the result. The search was completed after two such rounds. Global optimality has not been proven.
- The balance address is `keccak256(abi.encode(account, uint256(0)))`. `keccak256(abi.encode(spender, keccak256(abi.encode(owner, uint256(1)))))` is used for permissions. Metadata and emissions are recorded in the code. For a non-zero transfer, the balance is checked for itself. Before subtraction, the adequacy of funds and the final allowance shall be checked. The upper limit of the balance sum follows from the preservation of fixed emissions.
- The `scenario.py` model calculates the expected effect on integers. In the three final builds, after each step, emission, four balances and 16 allowances are compared through public methods and corresponding slots displays. Status and events are taken from receipts, and returned bytes are verified through `eth_call` before the transaction. The constructor is checked by event, condition and actually established code.
- 56 major cases include 32 success, 20 failures, and four separate zero address calls via `eth_call`. Another 35 checks in `validation.json` were made from a new image after the candidate was selected. They cover all emissions, the limit 2²⁵⁶-2 and the decoding boundaries of ABI. Tests on a finite set of inputs do not establish equivalence for all states.
- In six major cases and one additional change, `typedBalance` replaced 100 bytes of `ERC20InsufficientBalance` with `0x`. All seven calls still ended in failure, with no events and no change of state. In the other scenarios, the answers coincided completely.

## Artifacts

`runtime.hex`, `creation.hex`, `Candidate.yul`, and `fixture.json` correspond to the selected configuration. Files with `reference.`, `typed.`, and `empty.` prefixes contain the bytecode of three builds. In `abi.json`, ABI is stored. The `fixture.json` and `fixture-empty.json` have three calls to run on full runtime with explicit slots of input and expected output.

`results.json` stores versions, compilation parameters, SHA-256 source, SHA-256 and Keccak-256 bytecode, search results and measurements. Bytecode hashes are calculated by bytes. `steps` arrays contain accurate inputs, responses to both error policies, and events. `before` and `after` indicate elements of the `states` array in the same file. The missing permits are zero.
