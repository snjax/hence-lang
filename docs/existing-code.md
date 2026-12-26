# Prove a contract that already exists

Solidity or Vyper has compiled the contract, perhaps it is already on a chain. Its bytes stay as they are. You write a Hence specification, and Hence proves that these bytes do what it says. The source code only gives hints, the theorem speaks about the bytes.

**The language cannot describe every such contract yet.** [What is missing](#what-has-no-words-yet) stands at the end.

Most of the draft comes from the code itself. The rest is a loop that an agent can run alone:

```sh
hence import INPUT WORK            # reads the bytes, writes a draft, compares both
hence import WORK --prove --json   # after each change of the draft
```

`INPUT` is a `.sol` or `.vy` file with `--compiler PROGRAM`, the JSON output of a compiler, an artifact of Foundry, or a folder with `runtime.hex`, `creation.hex` and `build.json`. Give `--runs`, `--via-ir` and `--evm` as in the original build. If the constructor refuses every guess, name its arguments, as in `--args '["alice", 1000]'`.

`WORK/NAME.hence` is the draft. It and `WORK/link.json` are yours, and no later run changes them. Everything else in `WORK` is written again.

## The loop

1. Read `differences`. Each one has a call, the state before it, and what the draft and the bytes do. **The bytes are right.** Change the draft until none is left.
2. Read `open`. These methods have a line `// TODO` or the reader refuses them. Write what the bytes do, and compare.
3. Read `untried`. No call has reached these statements, so nothing says that they are right. Try more calls with `--calls 5000` or another `--seed`. If they stay untried, look for the reason in the code.
4. Read `proof`. Methods without a difference are proved while others are still open, and only again after a change.
5. Stop when `proof.status` is `verified`. `WORK/package` then holds the package, and `hence verify WORK/NAME.hence WORK/package` checks it without you.

The comparison finds mistakes and proves nothing. `verdict: same` is no reason to stop.

Never change the bytes, and never make the specification say less so that the proof passes. If a method has no words yet, leave its `// TODO`.

## What the report means

| In the report | What to do |
| --- | --- |
| `kind: status` | One side reverts. Look for a missing or a surplus `require` |
| `kind: reason` | Both revert with other data. The order of the `require` lines decides which reason comes first |
| `kind: state`, `event`, `answer` | The named field, event or result differs |
| `kind: call` | Another contract gets another request, or none |
| `kind: invariant` | The bytes break an invariant of the draft, so it is too strong |
| `kind: order` | A method that enters during a call sees another state. Move the change above or below the call |
| `kind: reentry` | The bytes let other methods in during a call. `try` has the clause `during (...)`. `locked` are the methods that a lock keeps out |
| `kind: calldata` | An old compiler accepts calldata that Hence refuses. No draft can say this yet |
| `proposals` | An equation that held in every state seen. It is a guess. Add it if the proof needs it |
| `proof.open`, with `taken by` | A real call takes this path, and both sides agree on it. The proof lacks a fact |
| `proof.open`, without a call | Nothing came there. Often an invariant is missing that rules it out |
| `proof.open`, "it waits for" | Others can call an unfinished method while this one runs. Finish that method first |
| `proof.loops` | No invariant was found for this loop. Write it into `cuts` and `loops` of `link.json`, in the form of `loops.json` |
| `not linked` | Name the table of the code in `link.json`, as in `{"tables": {"Account.count": "count"}}`. The names stand in `lift.json` under `tables` |

## How to write what compilers do

| In the code | In Hence |
| --- | --- |
| Checked `a + b` of Solidity 0.8 | `require a + b < 2^256 else Panic(17)`, with `error Panic(uint256)` |
| Division by zero in Solidity 0.8 | `require b != 0 else Panic(18)` |
| `require(x, "text")` | `require x else "text"` |
| `revert Custom(a)` | `error Custom(uint256)` and `else Custom(a)` |
| A failed `assert` or index before Solidity 0.8, which takes all gas | `require x else invalid` |
| A square root in a loop | `let z = max ? { z * z <= x }`. The invariant of the loop is searched for |
| An internal function | Its statements at the place of the call |
| A token that may answer nothing | `Token.transfer(address, uint256): bool?` in the `abi` section, and `require answer else "text"` |
| An event without `indexed` | Its signature in the `abi` section, as in `event Moved(address, uint256)`. Otherwise the first three addresses are indexed |
| An address that another contract answers and that is called next | The interface answers with an endpoint, as in `move(address): Token` |
| Changes before a call | The same order. The proof compares what a reentrant call sees |

## What has no words yet

- calldata that is too short, which Solidity 0.4 and Vyper 0.2 accept
- surplus bits above an address or a small number, which Solidity before 0.8 cuts off
- a reason of its own for a call that fails, or for an address without a contract, as in SafeERC20 of OpenZeppelin
- the number of the block and the id of the chain
- a fallback that answers unknown selectors, such as the one of WETH9
- `delegatecall`, signed integers and arguments of type `bytes4`
