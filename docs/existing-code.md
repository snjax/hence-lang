# Prove a contract that already exists

Solidity or Vyper has compiled the contract, perhaps it is already on a chain. Its bytes stay as they are. You write a Hence specification, and Hence proves that these bytes do what it says. The source code only gives hints, the theorem speaks about the bytes.

**The language cannot describe every such contract yet.** [What is missing](#what-has-no-words-yet) stands at the end.

Most of the draft comes from the code itself. The rest is a loop that an agent can run alone:

```sh unrun
hence import INPUT WORK            # reads the bytes, writes a draft, compares both
hence import WORK --prove --json   # after each change of the draft
```

The comparison runs on Anvil, a part of [Foundry](https://getfoundry.sh). For a token it takes about 5 seconds and the proof about a minute.

`WORK/NAME.hence` is the draft. It and `WORK/link.json` are yours, and no later run changes them. Everything else in `WORK` is written again.

## What it needs

**A contract on a chain:** its ABI, a node, and the transaction that created it. An explorer shows the ABI and the transaction.

```sh unrun
hence import 0xTRANSACTION WORK --name Token --abi abi.json --rpc http://localhost:8545
```

Nothing is fetched except from this node. Without one, put three files into a folder and give the folder as `INPUT`:

| File | What it has |
| --- | --- |
| `runtime.hex` | The code of the contract, as `eth_getCode` answers it |
| `creation.hex` | The input of the transaction that created it, with the arguments at its end |
| `abi.json` | The ABI, as an explorer or a compiler writes it |

The arguments of the constructor are found and cut off, and the values that it wrote into the code are found as well. If another contract has created yours, its creation code stands in no transaction. Take it from a trace, or from an explorer that shows it.

**A project:** a `.sol` or `.vy` file with `--compiler PROGRAM`, the JSON output of a compiler, or an artifact of Foundry. Give `--runs`, `--via-ir` and `--evm` as in the original build. This way the draft also gets the names of events, errors and fields that the ABI does not have.

If the constructor refuses every guess, name its arguments, as in `--args '["alice", 1000]'`.

**One contract, not every contract with this code:** with `--this-creation` the arguments of the constructor become a part of its code. What they fix is a constant in the draft, for example `invariant name == "ApeCoin"`. The certificate then covers this one creation, not a creation with other arguments. The arguments come from the end of `creation.hex` or from `--args`.

## Importing Wrapped Ether

The original WETH9 contract accepts ether even when a call has an unknown selector. Its `deposit()` and fallback both credit the sender. You can recover these rules using just the three files above.

```sh unrun
hence import ./weth-input ./work --name WETH9 --prove
hence verify ./work/WETH9.hence ./work/package
```

Look for these lines in the generated contract. The intervening declarations and methods are omitted.

<!-- around: contract Wrapped {
HERE
} -->
```hence part
  relation balanceOf(address): uint256
  invariant sum(balanceOf) <= self.balance
  event Deposit(address, uint256)

  receive any() {
    emit Deposit(caller, paid)
    balanceOf(caller) += paid
  }
```

The importer compares the effects of empty calldata, short inputs and a sample of unknown selectors. If they agree, it proposes [`receive any()`](reference/methods.md#plain-ether). A plain `receive()` only accepts empty calldata. Verification checks the dispatch for arbitrary inputs, including selectors outside the sample.

When exactly one address ledger receives credits of `paid`, the importer compares its sum with the ether held after deployment and after changes. Extra ether can arrive without a deposit, so the proposed invariant allows a surplus. This bound helps prove that a credit cannot wrap around even in bytecode compiled before Solidity 0.8.

Use `--prove` on the first import to let Hence add a proved invariant to the draft. The report lists it under `proof.added`. On later runs the file stays yours. If a proposed invariant closes an open proof, `proof.with` lists the line to add before verifying again.

## The loop

1. Read `differences`. Each one has a call, the state before it, and what the draft and the bytes do. **The bytes are right.** Change the draft until none is left.
2. Read `open`. These methods have a line `// TODO` or the reader refuses them. Write what the bytes do, and compare.
3. Read `untried`. No call has reached these statements, so nothing says that they are right. Try more calls with `--calls 5000` or another `--seed`. If they stay untried, look for the reason in the code.
4. Read `unreached`. No call of these methods has succeeded, and the reasons say what the calls lacked.
5. Read `proof`. Methods without a difference are proved while others are still open, and only again after a change. If the draft has an invariant, such a proof is worth something only once every method keeps it, the constructor included.
6. Stop when `proof.status` is `verified`. Only then does the command with `--prove` end with exit code 0. `WORK/package` then holds the package, and `hence verify WORK/NAME.hence WORK/package` checks it without you.

The comparison finds mistakes and proves nothing. `verdict: same` is no reason to stop.

A report that still has work in it, here for a vault whose draft lacks a line:

```text
Vault: different, 636 calls in 6.2 s, branches of the code: 31 went both ways, 12 one way
DIFFERENT redeem(uint256), call
  draft: token: balanceOf(this)
  bytes: no call
  call:  {"from": "bob", "args": {"shares": 1}}
  state: {"asset": "token"}
DIFFERENT redeem(uint256), reason
  draft: no data
  bytes: "shares"
  call:  {"from": "alice", "args": {"shares": 1}}
  state: {"asset": "alice"}
UNTRIED line 33 never refuses: require sharesOf(caller) + x1 < 2^256 else Panic(17)
```

Bob has no shares, and the bytes stop before they call the token. The draft goes on, so a `require` is missing above that call. The second entry says with which reason: `require sharesOf(caller) >= shares else "shares"`.

`UNTRIED` is no mistake. No call has made this sum overflow, perhaps because none can. The proof covers such a line whether a call has reached it or not. So it may stay, and a report with `verified` does not list it any more.

## What you have at the end

`hence verify` prints for each method when it fails, with which reason, and how much gas it uses at most. The certificate covers every contract that was created with exactly this creation code, whatever its arguments. For a contract on a chain, two things remain to be compared. With a transaction as `INPUT` both come from the chain:

1. The input of the creating transaction begins with `WORK/creation.hex`. The rest are the arguments, `arguments` in `WORK/build.json`.
2. The contract that you mean is the one that this transaction created. `origin` in `build.json` has its address.

A proxy is a contract of its own, and the certificate of the code behind it alone says nothing about the proxy. `python3 -m backend.lift link WORK SOURCE --proxy FOLDER -o PACKAGE` joins the code behind it, WORK, with the proxy in FOLDER (its runtime.hex and creation.hex). The certificate then speaks about the account of the proxy, as long as the account that the proxy names has the code behind it; the report names this condition. For such a contract the report states for each method only how much gas is enough, `enough`, and no upper bound, since the theorem proves no more. It states no bound on a collision of hashes if the layout names inputs whose hashes the code holds, such as the slot of a mapping at a fixed key: the proof of that bound behind a proxy does not cover them yet.

## What the report means

| In the report | What to do |
| --- | --- |
| `kind: status` | One side reverts. Look for a missing or a surplus `require` |
| `kind: reason` | Both revert with other data. The order of the `require` lines decides which reason comes first |
| `kind: state`, `event`, `answer` | The named field, event or result differs |
| `kind: call` | Another contract gets another request, or none |
| `kind: invariant` | The bytes break an invariant of the draft, so it is too strong |
| `kind: order` | A method that enters during a call sees another state. Move the change above or below the call |
| `kind: inside` | A method that enters during a call reverts in the draft and succeeds in the bytes |
| "leaves its type" | The code does not check a sum, and it wraps around. Write `total = (total + n) % 2^256`. A `require` would be wrong. If a rule of the contract keeps the sum small, write that rule as an invariant |
| `kind: reentry` | The bytes let other methods in during a call. `try` has the clause `during any`, or `during (...)` with the methods that can come in. `locked` are the methods that a lock keeps out |
| `kind: calldata` | The bytes accept calldata that the draft refuses. `try` has the line `decodes ...` that says so. It does not look at the answers of other contracts, see `wide answers` below |
| `proposals` | An equation that held in every state seen. It is a guess until the proof is done |
| `proof.added` | `--prove` tries the proposals by itself. The new draft has these lines now, and they are proved like everything else. Read them: they are part of what the certificate says |
| `proof.with` | For a draft that was there before. An open goal needs a bound, and with these lines everything is proved. Nobody changes your file, so add them yourself |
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
| A call that passes on the reason of the other contract, as Solidity does it by itself | `call token.transfer(to, n) else its reason` |
| A call of a `view` before the first change | No `during`: only views can enter meanwhile, and they answer as before the call. The proof does not take a `during` there |
| Any other call of a contract without a lock | `during any`. The list form has to name **all** methods, views and `receive` included. A lock in the storage changes nothing about that: the methods enter and revert |
| `require(ok, "refused")` behind a low-level call | `send(to, n) else "refused"`, and the same behind `call` |
| A token that may answer nothing | `Token.transfer(address, uint256): bool?` in the `abi` section, and `require answer else "text"` |
| solc 0.4 and Vyper 0.2 read missing calldata as zeros. Every Vyper does it for the arguments of the constructor | `decodes short`, or `decodes short constructor`, as the first line of the contract |
| solc 0.4 to 0.7 cut off what stands above an address or a small number, and take every `bool` but 0 as true. They do so with arguments and with the answers of other contracts | `decodes wide`, or `decodes short wide` for both |
| Vyper 0.2 checks its arguments, but not the answers of other contracts | `decodes short wide answers` |
| `indexed` | Without a word the first three addresses are indexed. Everything else stands in the `abi` section, as in `event Staked(address, indexed uint256)` |
| An address that another contract answers and that is called next | The interface answers with an endpoint, as in `move(address): Token` |
| `unchecked { total += n; }`, and every sum before Solidity 0.8 without a library | `total = (total + n) % 2^256`, or `total += n` with an invariant that bounds it |
| `immutable`, on a chain | The folder has the code of the chain in `chain.hex`. `runtime.hex` has zeros at these places, as the compiler made it, and the certificate covers every value |
| `string` and `String[n]` | `String[n]`, where `n` is the greatest length that the code takes. The draft finds it, and reads the copying loops of any compiler by comparing the bytes for several lengths. An argument of the constructor without a limit gets `String[49152]`, because no creation is longer |
| Changes before a call | The same order. The proof compares what a reentrant call sees |

## When the compiler changes the proof

The `Purse` test contract lets a user withdraw ether with `take(amount)`. We imported
47 builds and checked each against its own generated draft.

| Compiler | Verified | Where the other builds stop |
| --- | ---: | --- |
| solc, legacy pipeline | 27 of 27 | |
| Vyper | 8 of 10 | Both Vyper 0.3.7 builds leave `take` unfinished |
| solc, IR pipeline | 0 of 10 | One open condition on the reason for a revert |

Keep the two Vyper 0.3.7 builds as negative controls. On these builds `take`
can revert even when the transfer could succeed. The source alone would hide
that difference. The [replay fixture](../scripts/compiled_corpus.py) records it.

The IR drafts say `send(caller, amount) during any else "refused"`. The bytecode
checks how much room the reply needs **before** copying it. For a reply
near 2^64 bytes the code can revert with `Panic(65)` instead of `"refused"`.
The model of a foreign contract allows that reply even though an EVM contract
could not afford the memory. Passing the comparison on ordinary calls cannot
settle this case. Check `proof.open` before relying on a draft.

## What has no words yet

- answers of other contracts that are too short or too large for their type, which solc 0.4 and Vyper 0.2 accept
- two reasons for one call: its own text if the other contract is silent, and the reason of the other one if it gave any, as in SafeERC20 of OpenZeppelin. The same holds for a text of its own if there is no contract at the address
- a `string` argument of a method that takes any length, and the length of a stored text
- the number of the block and the id of the chain
- a fallback that reads the calldata. One that does not, such as that of WETH9, is [`receive any()`](reference/methods.md#plain-ether)
- `delegatecall`, signed integers and arguments of type `bytes4`
