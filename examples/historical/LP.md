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

## Full exchange and nested calls

[ExchangeActions.fem](ExchangeActions.fem) imports the checked base by name.
It adds 18 methods for ETH, token, peer and liquidity operations, the
liquidity and trade events and a payable `receive()`. The first 16 methods
retain their order, admission rules and response traces. The complete ABI
has 34 named methods, one receiver and six events. The receiver is only
selected for empty calldata.

The `Service` layer supplies typed, ordered effects. A call returning
a boolean must return a valid word. A native `send` uses its success flag
and ignores arbitrary return bytes. A failed outer operation rolls back
the whole nested trace. Each registered peer runs its own program and sees
its current balance including the incoming payment. During a nested call,
reads and writes to active ancestors are blocked. This is a deliberate
isolation policy for this model. Behavior of unregistered contracts such
as the asset or factory must be supplied separately as `Network.foreign`.

`Exchange.Full.translated` checks the action source bytes and imports.
`Full.inherited` and `Full.quote_iff` prove the relation with the base.
`Service.Network.Trace.isolated` protects persistent state across the
trace. These are gas-independent specification properties. They do not
certify execution of the historical deployment or any proposed bytecode.

```sh
lake build FormalEVM.DSL.Exchange.Extended FormalEVM.DSL.Service.Isolation \
  FormalEVM.DSL.Service.Json FormalEVM.DSL.Exchange.Setup FormalEVM.DSL.LP.Issue
lake env lean --trust=0 --run tests/ExchangeActions.lean
lake env leanchecker -v FormalEVM.DSL.Exchange.Full FormalEVM.DSL.Exchange.Extended \
  FormalEVM.DSL.Service.Isolation
```

## Matching the ABI to calldata

`IR.ServiceRoute.args_iff` equates the strict byte decoder with indexed
EVM reads, the ABI length condition and the method's argument checks.
`Exchange.Service.decodes` additionally checks zero value for the closed
16-method table. `Exchange.Service.Full.preserves` transfers these named
calls to the larger program. `Full.same` matches all 34 canonical signatures
up to reordering. `Full.enter` and `Full.receive` reach the corresponding
PCs in `Examples.ExchangeRouter`, which implements dispatch only. A matching
selector with malformed arguments can still reach an arm. `Full.invalid`
separates these inputs from misses, and the actual arm must reject them.

`IR.ServiceRoute.agrees` connects the outbound ABI encoder to the receiving
program. It requires the typed endpoint to be registered by the recipient.
`Exchange.Service.Full.peer` instantiates this with the three exchange-to-exchange
calls. `Full.native` covers the separate empty-calldata path for ETH payments.

```sh
lake build FormalEVM.Exchange.Peer
lake env lean --trust=0 --run tests/ServiceRoute.lean
lake env leanchecker -v FormalEVM.IR.ServiceWords FormalEVM.IR.ServiceSelector \
  FormalEVM.IR.ServiceBucket FormalEVM.IR.ServiceRoute FormalEVM.Exchange.Service \
  FormalEVM.IR.ServiceCall FormalEVM.Exchange.Peer
```

## Deposits and redemptions

`DSL.Exchange.Full.Liquidity.add_iff` and `remove_iff` relate the actual
methods to the functions in `DSL/Exchange/Liquidity/Spec.lean`. For valid
inputs these describe the entire set of admissible results and final states
given a list of replies. Missing, surplus or wrong-kind replies give no
execution. Malformed returns, token rejection and failed sends preserve
the starting state and include attempted calls in the trace.

The initial mint issues the entry ETH balance, including any pre-existing
funds. Further deposits pay floor of the token proportion plus **one**
even at an integral ratio. Withdrawals round both payments down. This
profile reads the external token balance. Direct transfers can affect
its prices. The separate-reserve pool has different accounting.

`Exchange.Liquidity.add` and `remove` connect these same outcomes to
`Proportion.run` for any checked placement of the arithmetic block.
This step starts after a successful reserve query and assumes the given
entry stack. The call instructions, journaling of child effects and
the surrounding EVM code require separate proofs.

```sh
lake build FormalEVM.Exchange.Liquidity
lake env lean --trust=0 --run tests/ExchangeLiquidity.lean
lake env leanchecker -v FormalEVM.DSL.Exchange.Liquidity.{Spec,Terms,Run,Settle,Ledger,Branch,Funded,Fresh,Add,Remove} FormalEVM.Exchange.Liquidity
```

### Direct exchanges

`DSL.Exchange.Full.Trade.admits_iff` uses one order type for the eight
ETH/token swap and transfer methods and empty calldata. It covers exact
input and output, nonpayable and deadline failures, price arithmetic,
slippage, optional change, token replies, ETH sends and logs. Success and
failure both preserve the local LP ledger. The service trace records
external effects for the world to execute. A successful ETH transfer
accepts arbitrary return bytes, while a token transfer must return true.

`Exchange.Trade.direct` links the same order to a placement of the price
subroutine after a successful balance read. The ambient ETH balance
includes the payment at entry. The ETH-to-token formula subtracts that
payment to obtain the input reserve.

```sh
lake build FormalEVM.Exchange.Trade
lake env lean --trust=0 --run tests/ExchangeTrade.lean
lake env leanchecker -v FormalEVM.DSL.Exchange.Trade.{Spec,Terms,Price,Step,Settle,Tail,Reserve,Entry,Admits} FormalEVM.Exchange.Trade
```

### Exchanges through a second pool

`DSL.Exchange.Full.Route.admits_iff` characterizes all eight token-to-token
and token-to-exchange methods over arbitrary external answers. It includes
factory lookup when the last argument names a token, an output quote when
needed, the reserve read, slippage checks, token collection, the payment
and the parent's event. A missing or surplus answer cannot certify a trace.

`Exchange.Route.quoteDispatch` and `paidDispatch` prove that the ABI wire
encoding selects the corresponding child method. The paid call always
selects a transfer, even on behalf of a parent swap. With a verified peer,
`DSL.Exchange.Full.Route.quotedFill` proves that a successful output quote
is positive. If the reserves stay unchanged, the caller pays that quote
and the transfer passes its entry checks, the child proceeds directly to
token settlement without a refund. Token payment can still fail.

`Exchange.Route.routed` connects the parent's arithmetic subroutine to its
DSL continuation after the reads. It requires positive amounts. The input
gate proves this for exact input. In exact output mode a verified quote
supplies the proof. An ABI-only peer may return zero, which is covered by
the DSL relation and tested explicitly. The subroutine proof excludes that
case. These results do not certify a complete nested EVM execution.

```sh
lake build FormalEVM.Exchange.Route
lake env lean --trust=0 --run tests/ExchangeRoute.lean
lake env leanchecker -v FormalEVM.DSL.Exchange.Route.{Spec,Terms,Paid,Forward,Reserve,Gate,Admits,Peer,Reads} FormalEVM.Exchange.Route
```
