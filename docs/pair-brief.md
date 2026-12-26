# Brief for an independent author

Thank you for testing Hence. You will describe two DeFi protocols from public documentation alone. We then try to build and verify them with a compiler that was frozen before you started. A failure is as useful to us as a success, so please do not adapt your protocols to what the tool may like.

The round starts after the engine is frozen. The operator sends you the frozen command-line archive, its checksum and the date of the freeze.

## What to read

* [Language reference](reference/index.md), with the [grammar](reference/hence.ebnf), for the source format
* [A tour of Hence](tour.md), [Writing good specifications](specifications.md) and [Patterns](patterns.md) for the first steps
* [Commands](cli.md), [Messages](messages.md), [State of the beta](beta.md), [Troubleshooting](troubleshooting.md) and [Trust assumptions](trust.md#core-engine) if you need them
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

We publish these files unchanged, so leave private details out of all of them: names of machines and users, paths outside of your project, and the content of notes or instructions that your tools showed you. If your tools showed you something about Hence or its developers, say in `notes.md` what kind of thing it was, but do not quote it.

Compute the expected results without Hence, by hand or with your own script. Cover every method, every error and event, the first and the last user, amounts of zero, and the numbers just below and above each limit.

### Format of `scenarios.json`

```json
{
  "accounts": ["admin", "alice", "bob"],
  "tokens": {"gold": {"alice": 1000, "bob": 50}},
  "contracts": {"feed": [["price(address)", ["gold"], [30]]]},
  "deploy": {"sender": "admin", "args": ["gold", "feed", 25]},
  "rejectedDeployments": [
    {"sender": "admin", "args": ["gold", "zero", 25], "error": []}
  ],
  "histories": {
    "first deposit": [
      {"sender": "alice", "call": "deposit(uint256)", "args": [100],
       "return": [100], "events": [["Deposited", "alice", 100]],
       "views": [["sharesOf(address)", ["alice"], [100]]],
       "tokens": {"gold": {"alice": 900, "this": 100}}},
      {"sender": "bob", "call": "deposit(uint256)", "args": [0], "error": ["ZeroAmount"]}
    ]
  }
}
```

**Names.** A name from `accounts`, `tokens` or `contracts` stands for its address. `this` is your contract and `zero` the zero address.

**Tokens and other contracts.** The operator supplies ordinary ERC-20 tokens with the listed balances. Every account has approved your contract for any amount. `contracts` stands for any other contract that you call, such as a price source. Each row is a call that it answers: the signature, the arguments and the results. It rejects every other call. Leave out `tokens`, `contracts` or `rejectedDeployments` if you do not need them.

**Histories.** Each one starts with a new deployment at time 2000000000. Every call has a `sender`, a `call` with its full signature and `args`.

| Field | Meaning |
| --- | --- |
| `return`, `events` | The exact result of a successful call and all events of your contract in order. State both, also when they are empty |
| `error` | The call fails with this error. `["Name", 5]` is a typed error, `["Error", "text"]` a text, and `[]` a revert without data |
| `views` | View methods after the call, in the same block: signature, arguments, results |
| `tokens` | Token balances after the call |
| `value` | Ether sent with the call |
| `time` | Seconds that pass before the call. Without it no time passes |
| `set` | New answers of a contract from `contracts`, before the call, in the same form: `{"feed": [["price(address)", ["gold"], [25]]]}`. They replace all its old ones. With `{"feed": []}` it rejects every call |

A call needs either `return` and `events` or `error`. The other fields of the table can be left out. `views` and `tokens` can also stand after a failed call, to show that nothing has changed. A view can be a call of its own, with its `return` and empty `events`.

All histories start from the same `deploy`, `tokens` and `contracts`. So the constructor gets the same arguments in all of them, and you cannot try a second set. Only deployments that fail can have other arguments, in `rejectedDeployments`.

**Values.** Write numbers as whole decimal numbers, also negative ones, and `true` or `false` for `bool`. Use texts for `string`, `"0x..."` for bytes and lists for arrays. A member of an `enum` is its position, starting from 0. The answers of `contracts` can only be numbers, names, `true` and `false`.

The operator checks the format when you send the files. You may correct mistakes of form at that point, but not the numbers.

## How to work

1. Write `README.md`, then the specification and the expected results.
2. You may run `hence explain Name.hence` from the frozen archive. It reads the file and lists the revert conditions. Keep every output. After the first run, change only what is needed to correct the syntax. If the language cannot express a rule, keep the rule in `README.md` and explain the problem in `notes.md`.
3. Do not run `build`, `verify` or `prove`, not even on a part of the project.
4. Create the checksums and send them to the operator before you send the files:

```sh unrun
sha256sum */* > SHA256SUMS
```

After that, nothing changes. The operator publishes the checksums, runs the frozen tool and shows you all results, including failures. If your specification contradicts itself, you may correct it once, and both versions are kept.

## Permission to publish

Hence is open source under the [MIT licence](https://opensource.org/license/mit). We would like to publish your files under the same licence, together with all results, also if the round fails. Please confirm this in writing before you start. Your statement should say

* that you wrote the files yourself and may publish them
* that they may be published under the MIT licence
* which name or alias should appear as the author

If you prefer other terms, tell the operator first. The round does not start without your written consent.
