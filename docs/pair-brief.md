# Brief for an independent author

Thank you for testing Hence. You will describe two DeFi protocols from public documentation alone. We then try to build and verify them with a compiler that was frozen before you started. A failure is as useful to us as a success, so please do not adapt your protocols to what the tool may like.

**Pending.** The round starts after the beta engine is frozen. The operator will send you the frozen command-line archive, its checksum and the date of the freeze.

## What to read

* [Core language](core-language.md) for the source format
* [Moving to the beta](beta.md), [Troubleshooting](troubleshooting.md) and [Trust assumptions](trust.md#core-engine) if you need them
* Anything about DeFi that is not part of this project

Do not read the source code, tests, examples, issues or design notes of Hence, and do not ask its developers for help. If the documentation is unclear, write down the question and the answer you assumed. The operator can only answer by improving the public documentation for everyone. If you use an AI assistant, give it the same material only, and tell us which one you used.

## What to write

Choose the rules, names and numbers yourself. Each project needs its own economic idea that you did not find in our documentation.

**A share vault.** People deposit an ERC-20 token, receive shares and redeem them later. Define what a share is worth and who gains from rounding. Add at least one rule that changes the calculation, such as a fee, a loss, a queue or two classes of shares.

**A collateralized lending market.** People deposit collateral in one token and borrow another. Define when a loan is safe, what it costs, and what happens when it stops being safe. Say where the price comes from and what the contract assumes about it.

Both projects must

* serve any number of users, with balances for each address
* move real tokens through calls to other contracts
* compute at least one amount as the greatest or least number that satisfies a condition
* use events, typed errors and at least one action that only some callers may take

State limits only where the protocol needs them. If you want a cap because it makes sense for users, write it. Do not add one to help the tool.

## What to deliver

One directory for each project:

| File | Contents |
| --- | --- |
| `README.md` | The protocol in plain words, written first. Include a worked example with numbers, and every reason why a call may fail |
| `Name.hence` | The specification. The contract has the same name as the file |
| `properties.md` | Two or more claims that must hold over any history. For the vault, include what happens to the value of a share. For the market, include where every unit of the loan token is |
| `scenarios.json` | Calls with expected results, in the format below |
| `notes.md` | Open questions, assumptions, ideas you could not express, tools you used, and any earlier contact with this project |

Compute the expected results without Hence, by hand or with your own script. Cover every method, every error and event, the first and the last user, amounts of zero, and the numbers just below and above each limit.

### Format of `scenarios.json`

```json
{
  "accounts": ["admin", "alice", "bob"],
  "tokens": {"gold": {"alice": 1000, "bob": 50}},
  "deploy": {"sender": "admin", "args": ["gold", 25]},
  "histories": {
    "first deposit": [
      {"sender": "alice", "call": "deposit(uint256)", "args": [100], "return": [100],
       "events": [["Deposited", "alice", 100]],
       "views": {"sharesOf(address)": [["alice"], [100]]},
       "tokens": {"gold": {"alice": 900, "this": 100}}},
      {"sender": "bob", "call": "deposit(uint256)", "args": [0], "error": ["ZeroAmount"]}
    ]
  }
}
```

* Every history starts from a new deployment. A name from `accounts` or `tokens` stands for its address, and `this` for your contract.
* The operator supplies ordinary ERC-20 tokens with the listed balances. Every account has approved your contract for any amount.
* `return`, `events` and `error` give the exact result. An empty `error` list means a revert without data. After a failed call nothing changes.
* `views` lists arguments and results of view methods after the call. `tokens` lists balances after the call. Give only the values you want checked.
* `"time": 86400` before a call moves the clock forward by that many seconds. `"value"` sends ether.
* Write all numbers as whole decimal numbers.

## How to work

1. Write `README.md`, then the specification and the expected results.
2. You may run `hence explain Name.hence --engine core` from the frozen archive. It reads the file and lists the revert conditions. Keep every output. After the first run, change only what is needed to correct the syntax. If the language cannot express a rule, keep the rule in `README.md` and explain the problem in `notes.md`.
3. Do not run `build`, `verify` or `prove`, not even on a part of the project.
4. Create the checksums and send them to the operator before you send the files:

```sh
sha256sum */* > SHA256SUMS
```

After that, nothing changes. The operator publishes the checksums, runs the frozen tool and shows you all results, including failures. If your specification contradicts itself, you may correct it once, and both versions are kept.

Agree with the operator in writing on how your files may be published and which name to use, before you start.
