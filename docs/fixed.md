# Calling a token

A user calls `collect(50)` after approving the collection contract. The user is the caller of `collect`. The token sees the collection contract as the caller of `transferFrom`. Mixing up the two addresses spends the wrong allowance.

Use the **Fixed** profile for this example. It embeds the contract in a Lean file. Only load trusted Lean sources, which can execute code even during verification.

## External calls and trust

[Collection.lean](../examples/fixed/Collection.lean) reads its own token balance and requests a transfer from the caller's account. The constructor receives the token address.

```lean
import Hence.DSL.Fixed.Contract
import Hence.DSL.Fixed.Peer
open Hence DSL.Fixed DSL.Fixed.Concise DSL.Fixed.Peer

interface Asset {
  view balanceOf(address) : uint256
  external transferFrom(address, address, uint256) : bool
}

contract Collection (s, msg) {
  state token, last : Nat
  invariant s.token < 2^160
  constructor(asset : address) => return {token := asset}
  view stored() : uint256 => s.last
  view balance() : uint256 => readFrom s.token Asset.balanceOf(msg.self)
  external collect(n : uint256) => do
    requireTrue s.token Asset.transferFrom(msg.sender, msg.self, n)
    update s { last = n }
}
```

`readFrom` performs a static call. The expression `msg.self` refers to the collection contract. A successful `collect(50)` requires `transferFrom` to return `true` and records 50 in `last`. Two successful calls for 50 and 20 leave `stored()` equal to 20. The field tracks only the latest request.

There are three ways to reason about an external contract.

1. **Interface** specifies the request and the response format. An arbitrary token could return `true` without moving any funds.
2. **Assumption** lets you rely on an explicit property of a successful single-word `view` response. See [Assumed.lean](../Hence/DSL/Fixed/Assumed.lean). The conclusion depends on that assumption.
3. **Verified bytecode** can be linked to the caller with `link-roles --peer` or a project. [Pool.json](../examples/fixed/Pool.json) names the [SharePool](../examples/fixed/SharePool.lean) client and its providers. Check the report for code at each address, the request scope and the history assumptions. The `--token` flag selects the specialized `Token.code` model. Use `--peer` to link a `Token.lean` package.

A fully guarded Fixed contract rejects reentrant calls, including `view` calls, while the lock is held. The `--direct-entry` optimization is available for proven local methods with no external calls. An ABI check alone gives no safety guarantee for arbitrary callbacks or flash loans.

For eligible `requireTrue` calls the compiler can [publish the completed update](reentrancy-guide.md) before the external call. The callee can read the new state and perform a nested transition. Check that your protocol allows this order. A failed call restores the journal at entry. The [flash loan example](flash-policy.md) allows the borrower to invoke one named handler during a specific phase.

## Build the example

```sh
src=examples/fixed/Collection.lean
out=.work/Collection
bin/hence build "$src" "$out" --engine fixed --trust native
bin/hence verify "$src" "$out" --engine fixed --trust native
```

This run trusts Lean's native evaluator. To bind a client to known runtime bytes, see [linked contracts](network.md).
