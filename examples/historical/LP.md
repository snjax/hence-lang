# LP methods after V1 setup

[LiquidityToken.fem](LiquidityToken.fem) declares the nine LP methods of
[the exchange](../../experiment/uniswap/upstream/uniswap_exchange.vy).
The example starts after setup. The exchange supplies the existing LP
balances, allowances and total. Minting and burning during liquidity changes
belong to the exchange.

A `Provider` is keyed by its owner address. An external parameter of this
type contributes one ABI address. `Provider(msg.sender)` takes the caller
of this invocation. The `move` transition has no selector.

The two updates in `move` constrain a single final state. The invariant
fixes the missing debit in `src.units = ?`. When both owners are the
same the balance is unchanged. A delegated self-transfer still spends
allowance. Address zero is legal and an allowance of 2^256 − 1 decreases
like every other allowance. The LP parser preserves the two `bytes32`
metadata outputs separately from `uint256` words.

## Reproduce

Run from the repository root.

```sh
lake build FormalEVM.DSL.LP.Source FormalEVM.DSL.LP.Execution \
  FormalEVM.DSL.Source.Json FormalEVM.DSL.TokenSource FormalEVM.DSL.PoolSource \
  FormalEVM.DSL.CellSource FormalEVM.DSL.Inventory.Source
lake env lean --trust=0 --run tests/Source.lean
lake env leanchecker -v FormalEVM.DSL.LP.Source FormalEVM.DSL.LP.Execution
```

`LP.translated` checks the closed list of source bytes against the entire
contract and nominal outputs. The test independently reads the current file,
checks those bytes and compares all nine output types. `LP.view_iff`,
`LP.transfer_iff`, `LP.approve_iff` and `LP.transferFrom_iff` characterize
admitted results, logs and state for valid inputs and any `LP.Valid` ledger.
This layer contains no EVM execution assumptions.

## Reusing the grammar

`FormalEVM.DSL.Source.parse` takes the raw contract bytes and optional
`Source.Imports`. Interface and address bindings are keyed by name.
`links distinct` checks the supplied addresses for duplicates. An endpoint
declares `using Payment` for ABI alone, `using Payment assumed Policy` for
a named assumption or `using Payment certified Policy` for a named proof
obligation. Resolving the last obligation requires a separate proof of the
linked code.

A declaration can introduce named address-keyed entities with Nat fields,
binary Nat relations, Nat and address state, constants, a constructor,
invariants, events, errors, internal transitions and external methods.
The shared parser accepts contracts independently of the backend profiles.
The profile adapters also handle deployment plans, flash callback windows,
and the inferred Inventory invariant. A successful parse alone makes no
claim about a backend or the existence of a unique result for a general
system of equations.

## Setup and quotes

[Exchange.fem](Exchange.fem) extends the LP declaration with one-time
setup, two address getters and the four historical price methods. The
`except` clause replaces only the three metadata getters. Each has a
zero value until setup. The metadata invariant determines their precise
post-setup values. The base source is checked independently and is also
an input to `Exchange.translated`.

A quote requires a positive amount and consumes one reply from
`token.balanceOf(self)`. The ABI alone describes this dependency. A proof
against a particular token must additionally justify the observed reply.
An amount of zero rejects before the query. Both quote directions check
the original word bounds on products and sums. Exact output rounds by
adding one even when the division is exact.

The execution adapter supplies the current address, balance including
incoming value, value and timestamp through `Ambient.inject`. The frame
extends just the state observed for this call. `Ambient.admits` requires
canonical zeroes in the four reserved locations in persistent state
and unchanged environment values throughout the admission relation.
The layer for decoded methods assumes the adapter enforces payability
and ABI validity before entry.

Run the checks for the 16-method base model with these commands.

```sh
lake build FormalEVM.DSL.Exchange.Source FormalEVM.DSL.Exchange.Setup \
  FormalEVM.DSL.Exchange.Ledger FormalEVM.DSL.Exchange.Quote
lake env lean --trust=0 --run tests/Exchange.lean
lake env leanchecker -v FormalEVM.DSL.Exchange.Source FormalEVM.DSL.Exchange.Setup \
  FormalEVM.DSL.Exchange.Ledger FormalEVM.DSL.Exchange.Quote
```
