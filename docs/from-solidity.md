# Coming from Solidity

You know Solidity and want to read or write Hence. This page shows what becomes of the things you use every day.

The main difference: a Solidity contract says **how** a call computes, and you hope that nothing else can happen. A Hence contract says **what** is true after a call, and Hence proves that the bytecode does this and nothing else. So many habits that protect a Solidity contract are not needed, and some questions that Solidity never asks have to be answered.

## The same contract twice

A bank for ether, with a fee of 1 % on each withdrawal. In Solidity:

```solidity
contract Bank {
    address public owner = msg.sender;
    mapping(address => uint256) public balanceOf;
    uint256 public fees;

    error NotOwner();

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner();
        _;
    }

    function deposit() external payable {
        balanceOf[msg.sender] += msg.value;
    }

    function withdraw(uint256 amount) external {
        balanceOf[msg.sender] -= amount;      // before the call, against reentrancy
        uint256 fee = (amount + 99) / 100;    // rounded up
        fees += fee;
        (bool ok,) = msg.sender.call{value: amount - fee}("");
        require(ok, "not paid");
    }

    function collect() external onlyOwner {
        uint256 amount = fees;
        fees = 0;
        (bool ok,) = owner.call{value: amount}("");
        require(ok, "not paid");
    }
}
```

In Hence:

```hence verified
contract Bank {
  entity Client(who: address) { balance: uint256 }
  state owner: address
  state held, fees: uint256
  invariant sum(Client.balance) == held

  error NotOwner()

  constructor() { owner = caller }

  transition onlyOwner() { require caller == owner else NotOwner() }

  external payable deposit() {
    Client(caller).balance += paid
    held += paid
  }

  external withdraw(amount: UInt) {
    let fee = min ? { 100 * fee >= amount }
    Client(caller).balance -= amount
    held -= amount
    fees += fee
    send(caller, amount - fee)
  }

  external collect() {
    onlyOwner()
    let amount = fees
    fees = 0
    send(owner, amount)
  }

  abi { view owner, fees, balanceOf = Client.balance }
}
```

What is different:

- **`held` and the invariant are new.** They say that the balances of all clients together are what the bank owes. In Solidity this sentence stands in a comment, at best.
- **`collect` gives the amount a name first.** All changes happen together at the end, so `send(owner, fees)` below `fees = 0` would still send the old amount. A line that looks like zero and is not is refused.
- **The fee has no rounding trick.** `min ?` asks for the least fee that is at least 1 %.
- **Nothing guards against reentrancy,** because nobody can enter while the contract waits for a payment.

## Word for word

| Solidity | Hence |
| --- | --- |
| `;` at the end of a statement | Nothing |
| `uint256 public x;` | `state x: uint256`, and `view x` in the `abi` section |
| `uint256 x = 5;` as a field | `state x: uint256`, and `x = 5` in the constructor. Without it the field begins with zero |
| `mapping(address => uint256) balance` | `entity Holder(who: address) { balance: uint256 }`, used as `Holder(a).balance` |
| `mapping(address => mapping(address => uint256)) allowance` | `relation allowance(address, address): uint256`, used as `allowance(a, b)` |
| `mapping(uint256 => Order) orders`, with a `struct Order` | `entity Order(id: UInt) { … }`, used as `Order(7).price` |
| `bytes4 id` | `id: UInt`, and `bytes4` in the [`abi` section](reference/abi.md) |
| `enum`, `event`, `error`, `constant` | `enum`, `event`, `error`, `const` |
| `immutable` | A `state` field that [only the constructor sets](reference/state.md#constructor), without a keyword. If you know the value before the build, take a `const` |
| `msg.sender`, `msg.value`, `block.timestamp`, `address(this)` | `caller`, `paid`, `now`, `self` |
| `address(0)` | `zero` |
| `1 ether`, `1 gwei`, `7 days` | `10^18`, `10^9`, `7 * 86400`. A `const` can give them names |
| `a ** b`, `x++`, `delete x` | `a ^ b`, `x += 1`, `x = 0` |
| `require(c, "text")`, `if (!c) revert E(x);` | `require c else "text"`, `require c else E(x)` |
| `revert E(x);` in a branch | `require false else E(x)`, or better the condition itself |
| `event E(address indexed a, uint256 n)` | `event E(address, UInt)`. The first three addresses are indexed, records and endpoints included, and the [`abi` section](reference/abi.md#events) can choose others |
| `function f() external`, `external view`, `external payable` | `external f()`, `external view f()`, `external payable f()` |
| `constructor(address a) payable` | `constructor(a: address) payable`. Here the word stands behind the parameters, as in Solidity |
| `receive() external payable` | [`receive()`](reference/methods.md#plain-ether) |
| `fallback() external payable`, if it does not read the calldata | [`receive any()`](reference/methods.md#plain-ether) |
| `internal` function with statements | `transition` |
| `internal pure` or `view` function for a formula | `function` |
| `modifier` | A `transition` with a `require` in it, called in the first line. If it returns a `bool`, write `require onlyOwner()` |
| `payable(a).call{value: n}("")` with a check | `send(a, n)` |
| `token.safeTransfer(a, n)`, `token.safeTransferFrom(a, address(this), n)` | `pay n of token to a`, `receive n of token from a` |
| `x ? a : b` | `if x then a else b` |
| `contract A is B` | `contract A extends B` |
| `for` over a fixed set | `each k in Side { … }`, `sum k in Side { … }` |

## What you no longer do

**Checks, effects, interactions.** A payment may stand above or below the changes, wherever it is easiest to read. All changes happen together at the end, and while the contract waits for another one, every entry to it is closed. If somebody has to enter, for example to repay a flash loan, [`during`](reference/calls.md) names the method. The invariants then have to hold at that moment already.

**Overflow.** A `UInt` is a number without an upper end, and `a * b / c` never overflows in between. A result that does not fit its type reverts. So `mulDiv` and its relatives are not needed.

**Worry which value a line reads.** Every expression reads the fields as they were before the call. The habit from Solidity, to change a field first and then test it, log it or return it, would use the old value. So Hence refuses it:

<!-- around: contract Meter {
  state count: uint256
  event Moved(UInt)
  external move(n: UInt) {
HERE
  }
} -->
```hence refused part
count += n
require count <= 100
emit Moved(count)
```

```text
line 2: this line reads count, but line 1 has already changed count. All changes happen together at the end, so this would be the old value. Read it before that change, or name the new value, as in let after = x + n
```

If you want the new value, name it with `let`:

```hence verified
contract Meter {
  state count: uint256

  event Moved(UInt)

  external move(n: UInt) {
    let after = count + n
    require after <= 100
    count = after
    emit Moved(after)
  }
}
```

**Rounding by formula.** `(a + b - 1) / b` works, but the reader has to know what it means. `min ? { … }` says it, and the compiler finds the formula.

## What you have to do now

**Say how large a number can get.** With `uint256` a change that does not fit reverts, as in Solidity 0.8. With `UInt` in the state you promise that this never happens, so an invariant has to give the limit.

**State the rules.** Without an invariant the certificate says only that each method does what its lines say. The rule is what you would have checked with a fuzzer: totals, limits, a price that never falls.

**Read the reasons for a failed call.** `hence build` lists all of them. If a withdrawal can fail for a reason that you did not expect, somebody's money can be locked.

## Loops and lists

Nothing runs over a list whose length somebody else decides, so no call can become too expensive because of others. The usual ways around are the same as in good Solidity:

- **Total over all accounts:** a field and an invariant with `sum`.
- **Rewards for everybody:** a running amount for each unit, and each person settles on their own. See [staking](patterns.md).
- **Paying many people:** each of them takes the own part.

A fixed set is no problem. An `enum` gives it names, and `each` and `sum` run over it:

```hence verified
contract Basket {
  enum Part { gold, silver, copper }
  const weight[Part] = [5, 3, 2]
  state amount: uint256[Part]

  external fill(n: UInt) {
    each k in Part { amount[k] += n * weight[k] }
  }

  external view total() = sum k in Part { amount[k] }
}
```

## Not in the language

If your contract needs one of these, Hence cannot express it today:

| Solidity | What to do |
| --- | --- |
| `keccak256`, `ecrecover`, `permit` | Ask another contract. You then trust its answer |
| `bytes`, arrays as arguments, `abi.encode` | Fixed lists such as `address[3]`, and one call for each element |
| `int256` | Two fields, or a side and an amount. In the answer of another contract the `abi` section reads it, as in the [price feed](../examples/patterns/FreshPrice.hence) |
| `try` … `catch` | A failed call to another contract undoes everything |
| `block.number`, `block.chainid`, `tx.origin` | `now` for time |
| Calls to other contracts in the constructor | A method that works once |
| Inline assembly, `delegatecall`, `selfdestruct` | [Upgrades](reference/upgrades.md) exist without them |

## Tools and storage

Wallets, explorers and other contracts see no difference: the package has an ordinary `abi.json`, and methods, events and errors have the same encoding.

The storage has another layout than solc would choose, and a field can be missing there if the others determine it. The report lists such fields under `computed`. Programs that read slots directly need it.
