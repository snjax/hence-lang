# Trust assumptions and audit scope

A certificate is a theorem in Lean about exact bytes. This page lists what has to be right so that the theorem means what you think, and what it does not say.

<a id="core-engine"></a>

## What has to be right

Hence is a beta, and the [plan](../BETA.md#milestones) says which milestones pass. This page describes what a reader of a certificate has to believe. There was no independent audit, and a contract that holds real assets needs one.

| Assumption | Why it is needed | What it does not cover |
| --- | --- | --- |
| The specification says what you want | The theorem compares the bytes with the approved source | A wrong price formula in the source gives a correct proof of a wrong price |
| Hence reads the source as you do | The theorem is about the meaning that our [reader](../Hence/Core/Spec/Parse.lean) and our [definition of the language](../Hence/Core/Spec/Meaning.lean) give to your text, and about our [encoding of calls](../Hence/Core/Exec/Abi.lean) | There is no second reader to compare it with. The report prints conditions that are easy to misread with all parentheses, see [how a source is read](reference/expressions.md#order-of-operators) |
| Each contract that yours calls as `certified` was created with the creation code of its package | The proof uses what the package of the called contract guarantees | Any other contract at this address, also a correct one with the same interface or the same runtime code. The certificate cannot see this. The report lists it under `deployment` |
| If your contract uses them: what its source assumes about other contracts, the code of a library at its address, and the code that an upgrade installs | The proof takes these conditions as given | Other answers, other code at the address of the library, or another second version than the certified one. The report lists these conditions too |
| The Lean model of the EVM matches Cancun | The theorem is about the model's execution | Other forks, consensus rules and client bugs. Ethereum has had two upgrades since then, Pectra in May 2025 and Fusaka in December 2025. We have not compared the model with all their rules. The gas bounds are proved for the prices of Cancun. They also count the 2,600 gas that a call without ether can cost more since Pectra, if the called account delegates to the code of a contract ([EIP-7702](https://eips.ethereum.org/EIPS/eip-7702)). Every method also has to fit into a transaction that pays 40 gas for each byte of its longest arguments ([EIP-7623](https://eips.ethereum.org/EIPS/eip-7623)). The next upgrade, Glamsterdam, [raises the prices of storage](https://blog.ethereum.org/2026/08/24/glamsterdam-repricing-testing) |
| Keccak-256 behaves like a random function | Storage uses hashed slots for tables with several keys | See below |
| Lean 4.35.0 and the program that starts it are right | Lean's kernel checks the proof. [core.py](../scripts/core.py) gives it your source and the bytes of the package, and reads which axioms the theorem uses | A changed copy of either on your machine |
| Native Lean evaluation is correct | Large finite checks run as compiled code | The report lists every fact established this way |
| The C compiler that ships with Lean translates the engine correctly | The finite checks and the questions to the solvers run as this machine code | With `--tactics interpreted` no such code takes part. The report says under `tactics` which way it was |
| Z3 and cvc5 are right when they answer `unsat` | Linear conditions about numbers are left to them, and the answer of one is enough. Z3 alone also gets short ones that multiply unknown numbers | `unknown`, a limit or an error proves nothing |
| Our translation gives the solvers the condition that Lean has to prove, and the answers about its cases are put together correctly | Lean sees only the answer, not the query | See [below](#solvers-and-native-evaluation) |
| The compiled engine in `.lake/build` was made from the sources beside it | `core.py` asks Lake whether anything has to be compiled again, and Lake compares the sources with its own records | A compiled file that somebody replaced. Lake does not notice it. If others can write to that folder, delete it and build the engine again |

The compiler, its intermediate representation, the hints and any generated implementation are not trusted. A mistake there can make a check fail, but it cannot make a certificate false. The package does choose three things that the theorem then speaks about: its gas bounds, the number `f` in the [bound for collisions](#the-hash-function), and the address of a library. The report shows them under `gas`, `storage` and `libraries`.

### What the theorem says

The theorem of a package without an upgrade is [`Open.Guarantee`](../Hence/Core/Sound/Open.lean). It speaks about histories: any number of transactions in which other people's code runs before, between and during the calls of the contract. That code can do anything the EVM allows, also with instructions that our model does not know.

| Claim | Where it stands |
| --- | --- |
| A call that succeeds returns what the specification says, stores the new state and writes exactly the declared logs | `Acts.done` |
| A call reverts only for a reason in the specification and with its error data. A call that the specification accepts succeeds if it has enough gas | `Acts.failed`, `Acts.done` |
| Enough gas is the stated bound plus the gas that the called and created contracts used. Refused calls do not count | `Acts.short`, `Talk.used` |
| A call uses at most the stated bound plus the gas that the called and created contracts used, however much gas it got and also if it reverts. The same holds for a creation, by a transaction or by one of our contracts. The price of a transaction itself comes on top. There are two exceptions, where the EVM takes all the gas: others call a method that changes something inside a static call, or a contract of ours creates another one at an address that is already in use. The second needs two equal addresses from Keccak-256 | `Acts.spent` in [Calls.lean](../Hence/Core/Sound/Calls.lean), `Begins` in [Package.lean](../Hence/Core/Sound/Package.lean), `Package.Raised` in [Offspring.lean](../Hence/Core/Sound/Offspring.lean) |
| A contract that is called gets all the gas that is left, except for the stated bound and the 64th part that the EVM keeps back. So a call to another contract does not fail because this one was stingy | `Visit.Meets.fed`, `Fed` |
| A successful call changes nothing else: no balance, nonce, code or storage of anybody. Whatever else changed, the called contracts did it | `Threads`, `Alone` |
| While a method waits for an external call, only the methods run that the source names in `during`. Every other call of the contract fails, views included. The one exception is a static call that our contract makes before it has changed anything: its views may still answer meanwhile, with the state before that call | `Package.Walk` in [Calls.lean](../Hence/Core/Sound/Calls.lean), `Visit.Spares.closed` in [Spares.lean](../Hence/Core/Sound/Spares.lean) |
| A creation ends as the constructor says, and between two transactions the storage holds a state that the specification can reach | `Begins`, `Settles`, `Explained.now` |
| No other storage of the contract changes. If a call changes a slot, the slot belongs to a field of the source, with keys of the types that the source gives them, and the specification changes the field for these keys in this call or in one that came back during it. Every slot that belongs to no field is zero, from the creation on. A call that reverts changes nothing. A contract with `upgradeable by` has one more word that the source does not name. It holds the number of the version that runs and the address of its code, is zero in a new contract, and only the upgrade changes it | `Guarantee.confined`, `Package.Lies` in [Confined.lean](../Hence/Core/Sound/Confined.lean), `Represents.rest`, and for one call [`Visit.Spares`](../Hence/Core/Sound/Spares.lean). The word of the version is `seat` in [Host.lean](../Hence/Core/Spec/Host.lean) |
| Transient storage of the contract is after every call as it was before. While others are called, all of it but the lock is zero | `Visit.Spares.transient`, `Package.At.quiet` |
| A creation moves exactly the ether that is paid, from the creator to the new contract. No other balance changes, and no code or storage of anybody else. In the new contract a slot has a value only where a field with a value lies, and its transient storage is empty | `Newborn` in [Newborn.lean](../Hence/Core/Sound/Newborn.lean), `Package.Founds` in [Deeds.lean](../Hence/Core/Sound/Deeds.lean) |
| If a contract of ours creates another one, the only other change is its own nonce, which grows by one as the EVM requires. If this creation fails, nothing but this nonce can have changed, and nothing is logged | `Talk.Leaves`, `Deed.Meets.spares` |
| No field is missing in that state: two valid states with the same storage have the same value in every field, for all keys that are words of their types. A field without a slot of its own follows from the others by an invariant, and the report lists it with this invariant under `computed` | `Guarantee.determined`. The theorems about [upgrades](../Hence/Core/Sound/Upgrades.lean) say it for each version |
| `sum` in an invariant adds up the field of every record once, and nothing else. There is one record for each value of the key: an address is below 2^160, and a number is below 2^256. `each` speaks about the same records. The storage determines the sum: two valid states with the same storage have the same one | `Total`, `Rule.Holds` in [Meaning.lean](../Hence/Core/Spec/Meaning.lean), `Spec.objects` in [Check.lean](../Hence/Core/Spec/Check.lean). The last sentence follows from `Guarantee.determined`, see `Package.Determined.sum` in [Open.lean](../Hence/Core/Sound/Open.lean) |
| The contracts may be there already when the history begins. Then each of them has to rest in a known state: its code is the runtime of the package, its storage holds this state and is zero everywhere else, and the state keeps the invariants. From this state on the same claims hold, and every later state follows from it. The report does not use this yet: it speaks about contracts that are created in the history. For a contract that is deployed already, somebody has to check these conditions first, and no command does that yet | `Standing`, `Since`, `Guarantee.exact` in [Open.lean](../Hence/Core/Sound/Open.lean). Every world that a history reaches fulfils them, `Certificate.standing` in [History.lean](../Hence/Core/Sound/History.lean) |
| Every call comes to an end if the calls it makes do | `Path.ends` in [Likely.lean](../Hence/Core/Sound/Likely.lean) |
| All of this fails only if two hashed inputs collide, and that is almost impossible | `Guarantee.likely`, see [below](#the-hash-function) |
| A run of our EVM model is such a history if its transactions are calls, of any contract, and creations of our contracts. The called contracts can create others, but the model runs a constructor inside a call only if it calls and creates nothing itself. So this is not proved for a foreign constructor that makes calls, nor for a transaction that creates a contract of somebody else | `Mined` and `Certificate.mined` in [Runs.lean](../Hence/Core/Sound/Runs.lean) |

It does not say:

* anything about blocks after the time that `--clock N` sets, if you use this option. The theorem then holds as long as every block time is below 2^N seconds, and so does the list of reasons to revert. The report shows the number as `clock`. Without the option `clock` is `null`, and the theorem holds for every block time.
* what is in the storage while a call to another contract keeps every method closed. A call of the contract fails then, and before the outer call ends the storage is again as stated above.
* that an upgrade clears old storage. The slots of a field that the second version no longer has keep their last values, unless a new field takes the slot. The second version never changes them, `Succession.kept` in [Handed.lean](../Hence/Core/Sound/Handed.lean).
* that the upgrade itself uses at most `gas` under `upgrade`, or a call after it at most `gasAfterUpgrade`. These numbers are proved to be enough, and no more than that. In the report of the first version, `gas` of the method that upgrades is an upper bound only for callers who may not upgrade.
* that an upgrade, or a call after it, fails only for a reason in the specification if 1,024 calls are already open. It can then fail without effect. In a transaction with 2^24 gas at most 63 gas can be left at this depth, which is too little to get there. This is a calculation of ours and not part of the proof.
* that the gas bounds are enough under other gas prices than those of Cancun. The next upgrade, Glamsterdam, [raises the prices of storage](https://blog.ethereum.org/2026/08/24/glamsterdam-repricing-testing). After it a call can need more gas than its proved bound.
* that the gas bounds are close to what a call really uses. The package chooses them, and they can be as high as the gas limit of a transaction, `blockGasLimit` in the report. The report shows the proved bounds as `gas`. If you check a package of others, look at these numbers.
* anything about an upgraded contract if its authority has installed other code than the certified second version. An account that delegates to the second version ([EIP-7702](https://eips.ethereum.org/EIPS/eip-7702)) has other code too, and its owner can change it at any time.
* anything about the fee that the sender of a transaction pays for gas. The model does not have it. That no other balance changes is meant for the ether that calls and creations send.
* that the contract holds as much ether or as many tokens as a `sum` says. The sum adds up what the contract has written down in its storage.
* where the events of a contract stand among those of the contracts that it calls or creates. The theorem fixes which events the contract itself writes in a call, and their order, see `Threads` in [Calls.lean](../Hence/Core/Sound/Calls.lean). The compiler writes each event where its `emit` stands in the source, before or after the external call, but this is not proved.
* anything about a contract that was created in another way than with this creation code and some arguments behind it. Equal runtime code is not enough.
* that a call which reverts asks other contracts only what the specification says. After the failure is certain it may call others. Nothing of it remains except the gas used.
* anything about a contract with certified callees if one of them was not created from its package, or about one with assumptions once an answer breaks them. What happened in earlier transactions stays true.
* anything about a contract with a library (`--library`) once the account of the library holds other code. While that account is empty, a method that asks the library can revert without effect. The same can happen at a call depth of 1024. The report says so under `libraries` and `deployment`.
* that a method can succeed. The report shows one creation that succeeds and, for each method, a successful call that was run on the model. For a method the entry can be `null`. Then the package shows none, which does not mean that there is none.
* that our description of foreign code covers a real chain. The rules for `CREATE2`, `SELFDESTRUCT` and precompiles of other contracts are definitions, and no proof compares them with a client.

### Instructions outside of the model

The model has the instructions that the compiler uses, and refuses the others: `SDIV`, `SMOD`, `ADDMOD`, `EXP`, `SIGNEXTEND`, `SAR`, `MSTORE8`, `ORIGIN`, `GASPRICE`, `EXTCODECOPY`, `EXTCODEHASH`, `BLOCKHASH`, `COINBASE`, `NUMBER`, `PREVRANDAO`, `GASLIMIT`, `CHAINID`, `BASEFEE`, `BLOBHASH`, `BLOBBASEFEE`, `CALLCODE`, `CREATE2`, `SELFDESTRUCT` and every byte that Cancun does not define, except for `INVALID`.

If the code of a package can come to one of them, `verify` rejects it with the reason `unsupported`, so [no such contract gets a certificate](../scripts/test_core_mutants.py). As a part of a constant the same bytes do no harm. The code of others may use all of them.

### When `verify` gives no answer

`verify` need not come to an end on a package that somebody made to keep it busy. It follows the code path by path. A path of the creation code may take 10,000 steps, so an endless loop there is rejected. Code with more than 8,192 paths from one entry is rejected as well, for example 40 independent branches in a row. But a proof for some thousand paths can still take hours. If you check packages of others by a program, set a time limit. Only the status `verified` accepts a package. No answer, a time limit or a crash does not.

A [test](../tests/core/machine/test_model.py) runs random programs in the model and in Anvil. In all our runs the two agreed. A program that comes to a refused instruction compares nothing, and the test says how many did.

### The hash function

Two different table entries could share a storage slot if their hashes collide. A change of one entry would then change the other as well. No proof can exclude this for a fixed hash function, because collisions exist.

**So everything that the theorem says about histories holds as long as no two of the hashed inputs collide.** This includes that no other storage changes. The certificate does not assume that the keys in use are separated. It states the condition, and a bound for the probability that it fails:

* The execution model takes the hash of the `KECCAK256` opcode as a parameter. A theorem holds for **every** hash function under which the queried inputs do not collide. No axiom about Keccak is added.
* A fixed bit in each hashed slot keeps the tables apart from ordinary fields. That separation holds for every hash function and needs no probability.
* For a uniformly random hash function, the probability of a collision is at most `q · (q − 1) · 2^f / 2^256`. Here `q` bounds all hash queries made by anyone, including the attacker's own computation, and a table record has at most `2^f` fields. The fields of a record lie next to each other, so two hashes count as a collision already if they differ only in the lowest `f` bits or in the fixed bit. The compiler of a package chooses `f`, and [the check](../Hence/Core/Storage/Layout.lean) refuses more than 5. For `q = 2^64` the probability is below `2^−123` with every package, and below `2^−125` with four fields.
* Lean proves this bound for an attacker who creates contracts, runs any other code and adapts to earlier results, as `likely` in [`Open.Guarantee`](../Hence/Core/Sound/Open.lean). In `q`, 30 gas burned by our contracts count as one query. For a creation by others all the gas that it may use counts. The field `exact` of the same theorem states correct behavior for every hash function without a collision. The report shows the bound under `storage`.
* The deployed chain uses Keccak-256, which is not a random function. Applying the bound to it is the **random oracle assumption**. It is a standard heuristic and not a theorem.

Selectors, event topics and contract addresses use the concrete Keccak-256.

### Solvers and native evaluation

[TASK.md](../TASK.md) allows both in the trusted base for the first release. With `--json` the report of each package says what its proof rests on. The report about a [property](checking/properties.md) has the last three fields too.

| Field | What it lists |
| --- | --- |
| `axioms` | Axioms of Lean's logic. The [gate](../untrusted/core_suite.py) allows `propext`, `Classical.choice` and `Quot.sound` only |
| `native` | Facts that Lean established by running code instead of reducing it in the kernel |
| `solvers` | Conditions that Z3 or cvc5 decided. Empty if the proof needs no solver |
| `tactics` | Whether Lean interpreted the search for the proof or ran it as machine code |

**Z3 and cvc5.** The prover asks whether a condition has a counterexample. Z3 gets every question. If it does not decide one quickly, Z3 and cvc5 work on it at the same time, and the first answer counts. If either of them answers `unsat`, the condition becomes an axiom of this certificate, and `solvers` names it. Lean checks neither the answer nor the query. Each question has a number, and Lean accepts an answer only with this number, so one that comes late or twice counts for no other question. So you believe Z3 and cvc5, each of them alone, and you believe that our [translation](../Hence/Core/Tactic/Solver.lean) states the same condition. The translation reads natural numbers with sums, differences that stop at zero, products with a constant, quotients and remainders by a constant, a choice between two numbers by a condition, comparisons and logical connectives. The rules about the solutions of an equation (whether there is one, how large it is, and which of two is larger) also ask about products of unknown numbers and small powers of them. Such a query is marked and goes to Z3 alone. The translation leaves out a premise that contains anything else and does not ask at all if the conclusion does. [Small examples](../tests/CoreSolver.lean) check each operation.

Some queries are too hard for one question. Then a [small program](../scripts/solver_server.py) asks about each case of the choices that the query contains. Z3 also confirms that these are all cases, and it proves intermediate values before they are used. You believe that the program puts these answers together correctly. The [search](../scripts/solver_unknowns.py) for useful values is not trusted. [Tests](../scripts/test_core_solver.py) give it wrong values and leave out cases.

`verify` asks the solvers again and accepts only answers from the same run. It also evaluates every fact under `native` once more before it prints the report. An axiom that merely has such a name is [refused](../scripts/test_core_trust.py). A query gets the same answer in every run, because the limits count the work of the solvers. The one exception is the clock, which is there for a solver that hangs. On a very slow machine it could also end one that still works, which can cost a proof but never make one. Two runs can still find different proofs of the same theorem, so their lists can differ. The programs of the engine stop if they find no Python with the [pinned versions](../requirements-solvers.txt) of Z3 and cvc5, and print the command that installs them.

**Machine code.** `hence build` runs the tactics as [machine code](../scripts/core_native.py), made by the C compiler that ships with Lean. So does `verify`. The kernel of Lean checks what the search finds, so a wrong translation of the search alone cannot prove anything. But the native checks above run as this machine code as well, and so does the part that asks the solvers and remembers their answers. For these you trust the compiler. `--tactics interpreted` does without it and takes several times longer.

Replacing solver answers and native checks with kernel proofs is planned after the release.

## Check a package yourself

`hence verify SOURCE PACKAGE` reads the expected behavior only from your copy of the source, and proves the theorem about the bytes of the package again. Nothing in the package has to be trusted, but look at these three in the report: its gas bounds, the number `f` in the bound for collisions, and the address of a library. Read under which conditions the theorem holds, too: `--json` shows them under `deployment` and `premises`.

The program that does this is [scripts/core.py](../scripts/core.py). It writes the source and the bytes into a Lean file whose last command is `core_verified`, starts Lean, and reads which axioms the theorem uses. [Certify.lean](../Hence/Core/Certify.lean) defines the command. The report names every solver answer and every native check that the theorem rests on.

Verification is no sandbox. It uses Python, Lean, Lake, the operating system and their caches on your machine. Take Hence from a checkout or an archive that you trust, and compare the SHA-256 of an archive before you install it.
