# Index of words

Words of Hence, and words that you may know from Solidity or Go, in the order of the alphabet. The [language reference](reference/index.md) has the same words by subject, and [Coming from Solidity](from-solidity.md) shows whole contracts side by side.

| Word | In Hence |
| --- | --- |
| `%`, `/` | [Remainder and quotient](reference/expressions.md#numbers), rounded down |
| `&&`, `\|\|`, `!` | [Conditions](reference/expressions.md#conditions) |
| `&`, `\|`, `<<`, `>>` | Bit operations [do not exist](limits.md#what-you-cannot-write) |
| `+=`, `-=` | [Change a field](reference/methods.md#change-a-field). Several of them add up |
| `:=` | [`let x = …`](reference/methods.md#names-for-values) |
| `;` | Nothing. A line break or a space [separates statements](reference/source.md#lines-spaces-and-comments) |
| `? :` | [`if c then a else b`](reference/expressions.md#a-value-that-depends-on-a-condition) |
| `?`, `max ?`, `min ?` | A number that [the build finds](reference/unknowns.md) |
| `a ** b` | [`a ^ b`](reference/expressions.md#numbers) |
| `abi` | [The names and types outside](reference/abi.md) |
| `abi.encode`, `abi.decode` | [Not yet](limits.md#what-you-cannot-write) |
| `address` | [Types](reference/types.md#addresses) |
| `address(0)` | `zero` |
| `address(this)` | `self` |
| allowance | A [`relation`](reference/state.md#tables-with-several-keys), as in the [token](patterns/tokens.md) |
| argument, parameter | [Methods](reference/methods.md#declaration) |
| array | A list of fixed length, or [one value for each member of an `enum`](reference/types.md#one-value-for-each-member) |
| `as` | [Another name outside](reference/abi.md#another-name-outside) |
| assembly | [Not in the language](limits.md#what-you-cannot-write) |
| `assert` | An [`invariant`](reference/invariants.md), which is proved and not tested |
| `assumed`, `assumption` | [Assume something](reference/calls.md#assume-something) about another contract |
| balance in ether | [`self.balance`](reference/calls.md#ether), and [what it has to cover](reference/invariants.md#the-ether-that-the-contract-owes) |
| `block.number`, `block.chainid` | [Not yet](limits.md#what-you-cannot-write) |
| `block.timestamp` | [`now`](reference/expressions.md#time) |
| `bool` | [Types](reference/types.md#all-types) |
| `break`, `continue` | There are no loops that need them. See [`each`](reference/methods.md#repeat-for-a-finite-set) |
| bytecode size | At most [24,576 bytes](limits.md#sizes) |
| `bytes` | [Not yet](limits.md#what-you-cannot-write) |
| `bytes32`, `bytes4` | [Bytes and texts](reference/types.md#bytes-and-texts) |
| `call` | [Call another contract](reference/calls.md#call-a-method) |
| `caller` | [The current call](reference/expressions.md#the-current-call) |
| cast, conversion | [What fits where](reference/types.md#what-fits-where) |
| certificate | The [theorem](trust.md#what-the-theorem-says) that the bytecode does what the source says |
| `certified` | [Use a verified contract](reference/calls.md#use-a-verified-contract) |
| checks, effects, interactions | [Not needed](from-solidity.md#what-you-no-longer-do) |
| comment | [`// …`](reference/source.md#lines-spaces-and-comments) |
| `const` | [Constants](reference/expressions.md#constants) |
| `constructor` | [Constructor](reference/state.md#constructor) |
| `contract` | [Contracts in a file](reference/state.md#contracts-in-a-file) |
| `create` | [Create a contract](reference/calls.md#create-a-contract) |
| `curve` | [Curves](reference/unknowns.md#curves) |
| `days`, `hours` | `86400`, `3600`, or a [`const`](reference/expressions.md#constants) |
| debit | `x -= n`. The [value before the call](reference/methods.md#change-a-field) has to cover it |
| default value | Every field begins [empty](reference/types.md#all-types) |
| `delegatecall` | Only inside of [upgrades](reference/upgrades.md) |
| `delete x` | `x = 0`, `x = zero` or `x = false` |
| division by zero | The call [reverts](reference/expressions.md#expressions-without-a-value) |
| `during` | [Who may enter while a call runs](reference/calls.md#while-a-call-is-running) |
| `each` | For every [member](reference/methods.md#repeat-for-a-finite-set) or every [record](reference/invariants.md#a-condition-for-every-record) |
| `ecrecover` | [Not yet](limits.md#what-you-cannot-write) |
| `else` | Behind a [`require`](reference/reverts.md#the-data-of-a-revert) or an [`if`](reference/methods.md#branches) |
| `emit` | [Events](reference/methods.md#events) |
| empty value | The table in [All types](reference/types.md#all-types) |
| `endpoint` | An address behind which you expect [an interface](reference/calls.md#interfaces-and-endpoints) |
| `entity` | [One record for each key](reference/state.md#records) |
| `enum` | [Enumerations](reference/types.md#enumerations) |
| equality | [Conditions](reference/expressions.md#conditions) |
| `error` | [Errors](reference/abi.md#errors) |
| ether | `paid`, `send` and [the balance](reference/calls.md#ether) |
| `event` | [Events](reference/abi.md#events) |
| `except` | In an [upgrade](reference/upgrades.md#a-correct-upgrade) and a [property](checking/properties.md#leave-out-a-method) |
| `extends` | [Take over another contract](reference/state.md#take-over-another-contract) |
| `external`, `public` | [Methods](reference/methods.md#declaration) |
| `fallback` | [`receive any()`](reference/methods.md#plain-ether), without the calldata |
| field | A value of the [state](reference/state.md#fields) |
| flash loan | [Who may enter while a call runs](reference/calls.md#while-a-call-is-running) |
| `for`, `while` | [`each`](reference/methods.md#repeat-for-a-finite-set) for a fixed set. Nothing [runs over a list of any length](from-solidity.md#loops-and-lists) |
| fraction | [A fraction that never falls](reference/invariants.md#a-fraction-that-never-falls) |
| `func`, `function` | A formula is a [`function`](reference/expressions.md#formulas), a method that others call is [`external`](reference/methods.md#declaration), and shared statements are a [`transition`](reference/methods.md#transitions) |
| gas | [A proved bound](reference/reverts.md#gas) for each method. What [costs little](little-gas.md), and a [comparison](gas.md) with other compilers |
| getter | [`view` in the `abi` section](reference/abi.md#public-values) |
| grammar | [hence.ebnf](reference/source.md#the-grammar) |
| hash, `keccak256` | [Not yet](limits.md#what-you-cannot-write) |
| `if` | A [branch](reference/methods.md#branches), or a [value](reference/expressions.md#a-value-that-depends-on-a-condition) |
| `immutable` | A field that [only the constructor sets](from-solidity.md#word-for-word) |
| `import` | [Import](reference/source.md#import) |
| `in` | In `each k in Side` and [`sum k in Side`](reference/expressions.md#finite-sets) |
| `indexed` | [Events](reference/abi.md#events) |
| inheritance, `is` | [`extends`](reference/state.md#take-over-another-contract) |
| `int256` | A number with a sign can only [travel](reference/abi.md#how-values-travel) |
| `interface` | [Interfaces and endpoints](reference/calls.md#interfaces-and-endpoints) |
| `internal`, `private` | A [`transition`](reference/methods.md#transitions) or a [`function`](reference/expressions.md#formulas). Every field is private until a [`view`](reference/abi.md#public-values) shows it |
| `invariant` | [What holds after every call](reference/invariants.md) |
| key | Of a [record](reference/state.md#records) or a [table](reference/state.md#tables-with-several-keys) |
| `let` | [Names for values](reference/methods.md#names-for-values) |
| library | [`hence build --library`](cli.md#build-a-package) moves code into one |
| limit | [All limits](limits.md) |
| `mapping`, `map` | [`entity`](reference/state.md#records), or [`relation`](reference/state.md#tables-with-several-keys) for several keys |
| `memory`, `calldata`, `storage` | The compiler decides [where a value stands](reference/state.md#where-the-values-are-stored) |
| message of the tool | [Index of messages](messages.md) |
| `modifier` | A [`transition`](reference/methods.md#transitions) with a `require` |
| `msg.sender`, `msg.value` | `caller`, [`paid`](reference/expressions.md#the-current-call) |
| names | [Which names are possible](reference/source.md#names) |
| `new` | [`create`](reference/calls.md#create-a-contract) |
| `nil`, `null` | Every value exists. An empty address is [`zero`](reference/types.md#addresses) |
| `nondecreasing` | [A fraction that never falls](reference/invariants.md#a-fraction-that-never-falls) |
| `nonReentrant` | Every method is [closed while a call runs](reference/calls.md#while-a-call-is-running) |
| `now` | [Time](reference/expressions.md#time) |
| `of` | In [`pay n of token`](reference/calls.md#tokens) |
| operators, precedence | [Order of operators](reference/expressions.md#order-of-operators) |
| order of statements | [All changes happen at once](reference/methods.md#all-changes-happen-at-once) |
| overflow | Cannot happen in a calculation. A result that [does not fit](reference/types.md#numbers) reverts |
| package | The folder that [`hence build`](cli.md#the-files-of-a-package) writes |
| `paid` | The ether [that came with the call](reference/expressions.md#the-current-call) |
| `pay` | [Send tokens](reference/calls.md#tokens) |
| `payable` | [Methods](reference/methods.md#declaration) that accept ether |
| `permit` | [Not yet](limits.md#what-you-cannot-write) |
| price | [Prices from others](patterns/oracles.md) |
| `product` | [Finite sets](reference/expressions.md#finite-sets) |
| `property` | [A rule that should follow from the source](checking/properties.md) |
| `pure` | A [`function`](reference/expressions.md#formulas), or an `external view` |
| `range` | [`each`](reference/methods.md#repeat-for-a-finite-set) |
| `receive` | `receive n of token` [takes tokens](reference/calls.md#tokens), and `receive()` accepts [plain ether](reference/methods.md#plain-ether) |
| record | One of the objects of an [`entity`](reference/state.md#records) |
| reentrancy | [While a call is running](reference/calls.md#while-a-call-is-running) |
| `relation` | [Tables with several keys](reference/state.md#tables-with-several-keys) |
| report | What [`hence build` prints](cli.md#build-a-package) |
| `require` | [Conditions](reference/methods.md#conditions) |
| `return`, `returns` | [Results](reference/methods.md#results) |
| `revert` | [When a call reverts](reference/reverts.md). `require false else E()` always does |
| rounding | [The greatest or the least number](reference/unknowns.md#the-greatest-or-the-least-number) |
| `safeTransfer` | [`pay` and `receive`](reference/calls.md#tokens) |
| scope | [How far a name reaches](reference/source.md#names) |
| selector | The first four bytes of a [signature](reference/abi.md#signatures-of-your-choice) |
| `self` | The address [of this contract](reference/types.md#addresses) |
| `selfdestruct` | [Not in the language](limits.md#what-you-cannot-write) |
| `send` | [Send ether](reference/calls.md#ether) |
| share price | [Vaults](patterns/vaults.md), and [a fraction that never falls](reference/invariants.md#a-fraction-that-never-falls) |
| slot | [Where the values are stored](reference/state.md#where-the-values-are-stored) |
| `state` | [Fields](reference/state.md#fields) |
| `string` | [`String[n]`](reference/types.md#bytes-and-texts) |
| `struct` | An [`entity`](reference/state.md#records) |
| `sum` | Over a [fixed set](reference/expressions.md#finite-sets), over [all records](reference/invariants.md#the-sum-over-all-records), or over [a part of them](reference/invariants.md#the-sum-over-a-part-of-the-records) |
| `switch` | `if … else if …`, see [branches](reference/methods.md#branches) |
| `then` | [A value that depends on a condition](reference/expressions.md#a-value-that-depends-on-a-condition) |
| `this` | `self` |
| token | [Take and send tokens](reference/calls.md#tokens), or [write one](patterns/tokens.md) |
| `transfer`, `transferFrom` | [`pay` and `receive`](reference/calls.md#tokens) |
| `transition` | [Statements with a name](reference/methods.md#transitions) |
| `true`, `false` | [Conditions](reference/expressions.md#conditions) |
| `try`, `catch` | [Not yet](limits.md#what-you-cannot-write) |
| tuple | `return (a, b)` and [`let (a, b) = …`](reference/methods.md#names-for-values) |
| `tx.origin` | [Not in the language](limits.md#what-you-cannot-write) |
| `UInt`, `uint256` | [Numbers](reference/types.md#numbers) |
| `unchecked` | Not needed, since the [compiler](reference/types.md#numbers) leaves out checks that a proof makes superfluous |
| unknown | [A value that the build finds](reference/unknowns.md) |
| `upgradeable`, proxy | [Upgrades](reference/upgrades.md) |
| `using` | Between an [`endpoint`](reference/calls.md#interfaces-and-endpoints) and its interface |
| `var`, variable | A [field](reference/state.md#fields), or a name that never changes, [`let`](reference/methods.md#names-for-values) |
| `view` | A [method](reference/methods.md#declaration) that changes nothing, or a [value for everybody](reference/abi.md#public-values) |
| `wei`, `gwei`, `ether` | `1`, `10^9`, `10^18` |
| `where` | A condition [behind the parameters](reference/methods.md#declaration) |
| `x++`, `x--` | `x += 1`, `x -= 1` |
| `zero` | The [empty address](reference/types.md#addresses) |
