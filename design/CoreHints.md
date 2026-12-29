# Core IR and checker hints

Interface between the untrusted backend (`backend/core/`) and the checker (`Hence/Core/`). Status: **draft 5**, matching the generated files. Nothing here is trusted. A wrong hint can only make a check fail.

## Implementation IR

`hence-core-ir/1`. Structured SSA over 256-bit words, in a text form for people and agents and an equivalent JSON form. Arithmetic wraps, as in the EVM. The IR has no implicit failures: every revert is written out.

```text
contract Limits
storage quota(address, address)

method draw(address grantor, uint256 amount) returns (bool) {
  me = caller
  q = sload quota[grantor, me]
  limited = ne q MAX
  if limited {
    ok = ge q amount
    require ok
    r = sub q amount
    sstore quota[grantor, me] r
  }
  return 1
}
```

| Group | Operations |
|---|---|
| Arithmetic | `add sub mul div mod addmod mulmod`, `mulhi a b` for the high word of a product, `muldiv a b d` and `divwide hi lo d` for a quotient known to fit |
| Comparison, bits | `lt gt le ge eq ne iszero slt sgt and or xor not shl shr byte` |
| Environment | `caller callvalue self timestamp selfbalance balance extcodesize` |
| Storage | `sload F[k…].field`, `sstore F[k…].field v`, and `tload`, `tstore` for transient families. Keys are logical. The IR never contains a slot |
| Memory | `array a[n]`, `aload a i`, `astore a i v`. Fixed size, zero initialized, one word per element |
| Control | `(x…) = if c { … yield v… } else { … yield w… }`, `(x…) = loop (v = init, …) invariant "…" measure "…" bound N { … break v… / continue v… }` |
| Interaction | `log Event(…)`, `(ok, size, r…) = call T.sig(args…) value v`, the same with `staticcall`, `(addr) = create Name(args…) value v` |
| Arguments | `argword n` for the word at byte `n` of the encoded arguments, `argsize` for their number of bytes. Only strings need them |
| Exit | `return v…`, `revert`, `revert Error(args…)`, `require c`, `require c else Error(args…)` |

`function f(a, b) -> n { … return x… }` declares a pure IR function and `(x…) = invoke f(a, b)` calls it. Functions are expanded in place. With `shared function` the code is emitted once if it is called more than once, see [functions](#functions). `receive { … }` handles empty calldata.

The IR has no `addmod`, `exp`, `sar` and `signextend`, because the compiler does not need them. The checker follows them in the code of others.

### From a specification

`backend/core/stock.py` turns the JSON of `scripts/core_spec.lean` into this IR without help. It chooses an implementation by the form of an equation and never by a name:

| Specification | Implementation |
|---|---|
| Exact arithmetic | Words of 256 bits, several of them where the proven bounds require it. A power of unknown size is only computed up to the number it is compared with |
| `min ?`, `max ?` | Division for a linear unknown, one square root for a quadratic, a cheap guess with two exact tests for other convex polynomials, bisection for any other monotone test |
| `= ?` | The difference that an invariant leaves, or a choice as above |
| Transitions used several times | One shared function |
| Calls that let nobody in | A transient word `lock`. Every method checks it. Methods that change state set it to 1, or to the number of the declared window |

A callee that returns nothing must have code. The bytecode reads EXTCODESIZE after the call for methods without results, and for `bool?` only if no data came back.

A number that travels as `(uint256,uint256)` is two words, the high one first.

### Strings

Before the lowering `backend/core/texts.py` replaces every string of at most M bytes by its length and ceil(M/32) data words. The bytes after the end of the string are zero in these words, so equal strings have equal words. A table `t: String[M]` becomes the tables `t.length`, `t.0`, `t.1` and so on. They are fields of one layout entry, and a write replaces all of them.

* **Arguments.** The word in the head is an offset from the first argument. The bytecode reverts unless the offset is below 2^64, the length is at most M, and the string lies within the data. It accepts any other offset, missing padding, and any bytes after the end of the string, which it clears. This is what Solidity accepts. A constructor reads the same words with CODECOPY to memory address 0, one at a time.
* **Results.** Each possible number of data words has its own RETURN, so memory offsets and sizes stay literals. `return` then has as many operands as the answer has words, offsets and lengths included.
* **Not supported.** Strings in calls, creations, events and errors. The compiler reports the line.

`Abi.static` in Lean rejects a package with a string among its arguments or results. `places` also names fields such as `t.length`, which are not tables of the specification. Until the checker knows both, such a contract can be compiled and tested but not certified.

All checks of a method come before its writes, and its events after them. The compiler emits only failures that the specification lists. Where a new value has to fit a word and no failure is listed, the bytecode does **not** check it. The compiler prints these places as `to prove`. The line is the one of the joined source that `core_spec.lean --source` prints, and a commit at the end of a method has its last line.

A number of the state has one word. For every place `to prove`, `backend/core/excess.py` looks for calls after a deployment that end in a larger number. If it finds some, the compiler refuses the source and shows the calls. If it finds none, nothing follows, and the certificate still has to prove the place.

A square root of one word takes seven steps and has no loop. For a polynomial of a higher degree, rounds with ordinary 256-bit numbers guess the solution, and two exact tests decide whether the guess or a neighbour is right. If not, or if a number is too large for these tests, the code goes the slow way: a bisection, or exact Newton rounds in long numbers. Their start is either a certain upper bound, a guess that the bytecode tests, or the least violating power of two. A wrong guess costs gas and never changes the result, and the gas bound counts the slow way.

### Choices of the build

| Option of `scripts/core.py build` | Effect |
|---|---|
| `--runs N` | Calls expected per deployment. The compiler compares several forms of each method by the sum of the claims plus the cost of the code over `N` calls. A larger `N` never raises a claim. Without the option there is one pass with the price for 200 calls. A runtime above 24,576 bytes is replaced by a shorter form or refused |
| `--callee SOURCE PACKAGE` | A contract that is created. Its creation code is taken from the package |
| `--library ADDRESS` | Moves the functions that only compute and are used several times to a library without state |

With `--library` the contract asks the library by STATICCALL at the literal address and reverts unless the call succeeds and returns exactly the words of the result. With the right library this only happens when gas runs out, or at the call depth of 1024. While the address has no code, the answer is empty and the contract reverts too. The files of the library are in `library/` of the package, with a source that says what each of its methods computes. The library tests no bounds of its arguments. `requires` in its hints has a row `{signature, words, law, beyond}` for each method. `words` is the number of its arguments, `law` the conditions under which it is right, in the form of an invariant over `["arg", i]`, and `beyond` a number above every result. The checker proves the library under these conditions, and whoever asks it has to show them at each call. So the library of one contract is not made for others. The hints then have `placement` with the address and the digests of both codes of the library, and the calls are listed in `calls` with `library: true`. A constructor keeps its functions. The gas bound of a method contains what the library uses and the 64th part of the gas that a call has to leave behind. The certificate reads what the library computes from its source and proves it from its bytes. It covers chains where the address holds these bytes or no code.

## Hints file

`hints.json`, format `hence-core-hints/1`. PCs, offsets and gas are JSON integers. Words of any size may be integers or `"0x…"` strings. Unknown fields must be ignored.

```sh
python3 -m backend.core tests/core/Token.ir -o out     # creation.hex runtime.hex hints.json ir.json
lake env lean --run scripts/core_spec.lean Factory.hence > Factory.json
python3 -m backend.core Factory.json Exchange.json     # a specification and the contract that it creates
```

| Field | Contents |
|---|---|
| `runtime`, `creation` | `{size, sha256}`. `creation` adds `{runtimeOffset, argsOffset}` |
| `layout`, `places` | The arguments of `Core.Package`, see below |
| `families`, `transient` | The same storage families in a readable form |
| `methods` | `{name, signature, selector, entry, line, gas}`. `entry` is the PC after dispatch. Methods are told apart by `signature`, since names can be overloaded |
| `receive` | `{entry, line, gas}` of the code for empty calldata, if there is any |
| `functions` | Code shared by several methods, see below |
| `library` | `{size, sha256, offset}` of the creation code of each contract that this one creates. It is the tail of the runtime and is reached as `CODESIZE - n` |
| `idle` | Gas bound of every input that selects no method |
| `cuts` | Loop heads, and joins where paths go on as one |
| `loops` | Annotations of the loop heads |
| `followed` | `true` if somebody has gone along every path of the code: each loop without a head ends after a number of rounds that the code itself gives, such as the copy of a constant text. Without it a loop that has no head is refused at once. If it is wrong, the engine stops at its limit of steps |
| `lock` | `{slot, windows}` of the lock in the transient storage, `null` if the code has none. Without this field it is taken to be slot 0 if the code uses transient storage |
| `calls` | `{pc, kind, signature, results, line}` for each CALL, STATICCALL and CREATE. A creation adds the name of the contract as `creates`, and a call of the library `library: true` |
| `version` | Number of a version that can be replaced. Its runtime begins with a fixed prologue of 118 bytes, see `backend/core/upgrade.py` |
| `move` | `{method, layout, places, blank}` of a version that replaces another one: the method that converts the storage, and where it finds the old and the new fields. `blank` lists the new tables with keys, which the method does not write. The certificate gives them places in the storage of the first version too and proves that they stay empty there |
| `lines` | `[pc, line]` pairs mapping code to source lines, for reporting open conditions |
| `fail` | PC of the shared empty revert |
| `example` | `{arguments, value, time, sender}` of a creation that succeeds. Lean runs it, and searches for another one if it fails |
| `examples` | One successful call for each method by `signature`, in the form of `example` of a method in the report. `build` searches them after the proof. `verify` runs each of them again and shows only those that do exactly what they say. It does not search for others |

### Layout

`layout` is the `Storage.Layout` and `places` maps every table to a `Place`. Only a field may be missing that an invariant determines from others with places, as `free + reserved + fees == 10000` does for each of the three. Lean decides this again (`Package.housed`), and the theorem says what follows: two valid states with the same storage have the same value in every field (`Package.Determined`). The report lists the fields without a place under `computed`, each with its invariant:

```json
{"entries": [{"direct": ["0x0"], "bits": 160},
             {"scalar": [1461501637330902918203684832716283019655932542976]},
             {"hashed": 0, "widths": [20, 32], "fields": 1}],
 "tagBytes": 12, "fieldBits": 0}
{"balance": {"entry": 0, "field": 0, "shift": 0, "bits": 256}}
```

A key of at most 16 bits, such as the index of an enumeration, gets a direct bank among the scalars. Its base is a multiple of the bank size, because the key is combined with it by OR. The banks of a direct entry are listed one by one.

For two to four narrow keys the compiler can use one rectangle per physical word. A rectangle is a `root` followed by `steps` with `row` and `size`, without a hash link. Each step adds its key times the stride in `row`. For keys of 8 and 16 bits, strides are 65536 and 1. The next word starts 16777216 slots later. The first root need not be aligned. Fields that share one word refer to the same entry at different shifts. An upgrade preserves the dimensions and skips the whole interval when allocating a new scalar.

In a layout with tagged hashes, `Layout.plain` checks all such rows for non-overlap, absence of wrap and a clear bit 161. It rejects any chain containing a hash link. Without tagged hashes the existing `Layout.chains` check applies to paths, including those imported from Solidity and Vyper. If the full rectangle would reach the upgrade slot, the native allocator keeps the hash scheme.

The slot of a hashed field is `(2^161 ||| H(tag, keys…)) ^^^ field`. With a 12-byte tag the first key is an address sharing the tag's word. The default layout may pack several fields into one slot. Each range starts at `shift` and spans `bits` bits. The verifier checks disjointness and coverage.

Two representations split a scalar across physical fields. The `part` tag selects the mathematical projection in [`Piece`](../Hence/Core/Exec/Statement.lean).

| Physical names | Tags | Representation of a value v |
| --- | --- | --- |
| `t.low`, `t.spill` | `compact`, `spill` | Let e = 2^65 − 1. Below e the pair is (v, 0). Otherwise it is (e, v). |
| `t.lo`, `t.hi` | `limbLow`, `limbHigh` | (v mod 2^256, ⌊v / 2^256⌋). The high part may use fewer than 32 bytes. |

The first layout uses storage. The common path needs only the word containing `t.low`. The second can use storage or two groups of constructor patches. [`Package.graven`](../Hence/Core/Exec/Placed.lean) requires both parts of a split scalar in the runtime. [`Package.graven_same`](../Hence/Core/Exec/Housed.lean) reconstructs a unique logical value from those parts. The single-word bound used to exclude impossible ABI errors applies only when the entire value fits one word. A verifier retry moves both digits together.

A field that only the constructor writes may have no slot. In that case `backend/core/fixed.py` puts it into the code, and its place lists every group of bytes that holds it, as `[first byte in the runtime, number of bytes, keys…]`:

```json
{"owner": {"code": [[54, 20]]}, "coins": {"code": [[812, 32, 0], [845, 32, 1], [240, 20, 1]]}}
```

A read is a PUSH, as wide as the type of the field. If only the call says which entry is meant, the code copies it out of a table behind the methods, where the entries stand 33 bytes apart as the data of PUSH32. `runtime.hex` has zeros in all these places, and the constructor fills them. Lean checks that no method writes the field, that every entry has a place, and that each creation fills every place with the entry (`Package.Image`, `Package.Fixed`). Contracts with upgrades, contracts that ask a library and tables with other keys than small enumerations keep such fields in the storage.

### Widths per key

The [placement planner](../scripts/core_lanes.py) can give two entries of the same table different widths. Run it from a checkout after `python3 -B scripts/core_native.py`. Use a new filename for each certificate.

```sh
python3 -B scripts/core_lanes.py examples/core/ThreePool.hence reserve accrued \
  --base 7 --certificate Plan.lean
lake env lean -DwarningAsError=true Plan.lean
```

The command above checks the selected tables in isolation. Add `--package PATH` to reserve the storage layout of a matching package. Every old slot remains occupied, including those of the selected tables. For example, the beta.3 pool has seven scalar words at slots 0 through 6 and a bank starting at 256. Slots 7 and 8 are available. The certificate records the exact specification, reserved layout and proposed fields. Replaying it uses `native_decide` on the checker alone. The caller must establish that the supplied layout belongs to the deployment.

For [ThreePool](../examples/core/ThreePool.hence), the invariant
`(reserve[k] + accrued[k]) * unit[k] <= 10^30` bounds each DAI value by `10^30` and each USDC or USDT value by `10^18`. The planner rounds 100 and 60 bits up to 128 and 64, then places the widest fields first. The checker accepts other sufficient widths. The key order is the declaration order of `Coin`.

| Slot | Bits 0–63 | Bits 64–127 | Bits 128–191 | Bits 192–255 |
| --- | --- | --- | --- | --- |
| 7 | DAI reserve, low | DAI reserve, high | DAI accrued, low | DAI accrued, high |
| 8 | USDC reserve | USDT reserve | USDC accrued | USDT accrued |

[Lanes.check](../Hence/Core/Storage/Lanes.lean) accepts whole values with at most 64 key tuples per table. This limits the search. It adds no input restriction to the protocol. Every legal key needs exactly one disjoint bit range, and the type or the invariants must prove its width sufficient. An unbounded `UInt` alone gives no such proof. Each new slot is below the upgrade word. The extended layout must pass `Layout.check` with exactly the original `Layout.risk`. A foreign mapping that would require an extra collision assumption rules out the extension.

For valid states, `Checked.same` proves that the words determine every selected value. `Checked.outside` separates the new slots from existing cells under the original collision premise. `Checked.store` preserves neighbours on a single field update. For a batch, `changes_once` and `Checked.commit` give one call to `EVM.Storage.State.store` per changed word, including all its updated fields, and zero calls for unchanged words. Unused bits stay zero. The batch models the final storage values. Moving writes across an external call or skipping an EVM instruction still requires the bytecode proof to account for observable effects such as reverts and gas.

The planner certifies a proposed layout. The normal compiler independently chooses a layout during [lowering](../backend/core/lanes.py). It considers a family of mutable tables with one enumeration key, two to four keys, different bounds and a strict saving in words. It skips versioned layouts, transient storage and builds with `--apart`. A constant key becomes a field access. Dynamic accesses share internal functions. The proof checks the selection for every valid key and the refusal paths for invalid ABI inputs.

For example, the beta.4 image uses slots 1 and 2. Its first word holds `accrued.@0` below `reserve.@0`. Its second holds `accrued.@1`, `accrued.@2`, `reserve.@1` and `reserve.@2`, in that order from the lowest bit. The hint for the third field of that word is

```json
{"reserve.@1": {"entry": 1, "field": 1, "shift": 128, "part": "lane", "width": 64}}
```

[Package.housed](../Hence/Core/Exec/Placed.lean) checks the physical slot, uniqueness, bounds and separation. [Package.laned_same](../Hence/Core/Exec/Housed.lean) reconstructs all legal keys from equal words. [Exec.fills_of](../Hence/Core/Exec/Tactic.lean) compares every slice of a changed word with the logical updates. The verifier uses the original invariant bounds even if the hints propose other widths. Exchanging two valid positions while keeping the bytes fixed fails the method proof. The separate planner certificate cannot replace any of these checks. Moving an existing deployment to this layout still requires a migration proof.

### Cut points

```json
{"id": "root/loop~13", "pc": 94, "kind": "loop", "method": "root", "line": 7, "depth": 4,
 "vars": [{"name": "y~9", "at": ["stack", 0]}, {"name": "s", "at": ["memory", 96]}],
 "stack": ["y~9", ["arg", 0], ["div", ["arg", 0], 2], 87],
 "clobbers": [[0, 32]], "stores": [], "logs": false}
```

* **Only the positions in `vars` change at a cut.** Every other stack word and memory word keeps the term it has on the incoming path, so no equation is lost. Replace each listed position by a fresh variable and continue. A path back to the head must agree with the first one everywhere else.
* A position is `["stack", i]`, counted from the top, or `["memory", offset]` for one aligned word.
* `clobbers` lists memory ranges the loop body writes and later overwrites before use. They are unspecified at the head. `stores` names the storage families the body writes, and `logs` says whether it emits events.
* `stack` describes all words for diagnosis. A name starting with `_` is a word nobody uses again.
* `kind` is `loop` or `join`. A join is optional and keeps the number of paths small.
* `split` is the pc of the JUMPI where paths part that all come to this cut. They leave the same state behind: equal stacks and memories of equal size, except for `vars` and `clobbers`, and no writes, logs or calls on the way. So a checker may go on from the cut once for all of them, with what was known at `split` and the statement of the cut. A checker that ignores `split` stays correct.
* `arms` is the most gas from that JUMPI, itself included, up to the cut. A checker that goes on once charges it instead of the cost of each way. A slot counts as warm behind the cut only if it was warm at `split`.
* `law` lists what holds for the words in `vars` of a join. The compiler derives it from the source: a conditional value, the checks inside an arm and a long division each say what they leave behind. Every way has to prove it on arrival, and the code behind the cut may use it.

A term in `law` speaks about the words at the cut and about those at `split`:

| Term | Word |
|---|---|
| a name of `vars` | The word at that position when the cut is reached |
| `["split", ["stack", i]]` | The stack word `i` just before the JUMPI at `split` |
| `["split", ["memory", offset]]` | The memory word there |
| `["split", ["store", slot]]` | The storage word of that slot there. The slot is a number, `["caller"]`, `["arg", i]`, or `["or", slot, slot]` |
| `["code", at, n]` | The number in the `n` bytes of the runtime from `at` on, which hold a field |

Each PUSH of a field in the code has a place of its own, so the same field is another word on each way. If it lies on the stack at a cut, its position is in `vars`, and `law` or the invariant of the loop says that it equals the field at one of its places.

A routine shares the joins that save the most, until few paths are left. A join whose statement would need a word that the code no longer keeps is not shared.

* `method` is the signature of the method, `receive`, or the name of a function. A cut inside a function is reached with a different stack below its `depth` words for each caller.

### Functions

```json
{"name": "price3", "entry": 9012, "stack": ["$ret", "a0_0", "a1_0"], "granted": [["<", ["stack", 1], 1024]], "results": 2, "memory": 192}
```

The caller pushes the arguments, then a literal return PC, and jumps to `entry`. The function removes its frame, leaves its first result on top and jumps back. Other results are in memory at 0, 32 and so on. It writes only below `memory`, and it may read the state, call other contracts and revert. `$exact` is the long part of a division: `(hi·2^256 + lo - r) / d` for the remainder `r`.

A walk that follows literal jump targets needs none of this. The table allows a checker to treat a function once.

### Expressions

A string is a variable, an integer is a literal and an array is an application.

| Sort | Heads |
|---|---|
| Atoms | `["arg", i]`, `["caller"]`, `["callvalue"]`, `["self"]`, `["timestamp"]`, `["load", family, keys, field]` |
| Word operations, modulo 2^256 | the names of the IR operations, such as `["add", x, y]` |
| Mathematics over `Nat` | `+ - * / % ^`, the functions `min max` and `["ite", condition, a, b]`. Subtraction truncates, as in Lean |
| Propositions | `<= < = != and or not =>` |

### Loops

```json
{"cut": "root/loop~13", "invariant": [["<=", "y~9", ["arg", 0]]],
 "measure": "y~9", "bound": 255,
 "solver": "newton"}
```

`measure` is a `Nat` expression over the cut variables that strictly decreases on every path back to the head. `bound` limits how often control returns to the head. `solver` optionally names a general theorem of `Hence/Core/Math` and its parameters:

| `solver` | Loop |
|---|---|
| `octave` | Bisection over exponents for the least power of two that violates the constraint |
| `newton degree=4 order=3 precision=… ratio=32 bits=113 rounds=25` | Newton steps from above for `p x <= m x + c`, as in `Newton.Ready`. `order` is `K` in `Newton.covers`, `precision` the least scaled slope, `ratio` bounds the start against the first violating number and `bits` bounds the unknown |
| `bisect` | Bisection for the last number that satisfies a monotone test |
| `division` | Quotient by a divisor `B >= 2^256` of two words. `constraint.below` is `[B]`, `constraint.above` the dividend `[A]`. The invariant is `A = Q*B + R`, the measure is `R`, and a dividend of `n` words takes at most `n+1` rounds |

The search loops also say what they solve. The prover builds the invariant of the search from these fields. `invariant` adds what else holds in every round:

| Field | Loops | Meaning |
|---|---|---|
| `constraint` | `octave`, `newton` | `below` and `above` list the coefficients of `z^0, z^1, …`. The loop searches the last `z` with `sum below[i]*z^i <= sum above[i]*z^i`. `above` has at most two entries |
| `test` | `bisect` | The condition that holds up to the solution. `"?n"` is the unknown |
| `top` | `octave`, `bisect` | The upper bound at the start, where the condition fails |

A coefficient is an expression over places at the head: `["stack", i]`, `["memory", offset]`, `["arg", i]`. A number of two words is `["+", low, ["*", high, 2^256]]`. If the code does not keep a coefficient itself, the hint computes it from its parts that the code does keep. A name of the program in such an expression means that no place holds the word any more, and the prover rejects the annotation.

The code of a solver computes with as many words as its coefficients need, so a round is right only for coefficients of that size. A function that several callers share cannot see where its arguments come from. The loops of the exact search therefore state these sizes in `invariant`, such as `["<", coefficient, 2^424]`. The prover proves them where a caller enters the loop, and may use them in every round. A loop in the method itself states no sizes, because its rounds know the path before them.

A function also says once at its entry what it takes for granted about its arguments: `granted` in its entry of `functions` is a list of conditions over `["stack", i]`, the least and the largest values of the arguments and, for a search, that zero passes the test if this does not follow. Shared searches state this, and shared transitions if something in them has to be proved on the way: a loop, or a statement that a join needs. The checker puts a cut without variables behind the first instruction of the function. So every caller has to prove these conditions, and every path in the function may use them. They are no assumptions of the theorem: a condition that some caller cannot prove leaves the package open.

Every memory word in `clobbers` exists before the first arrival at the head. Where the first round would have grown the memory, the compiler writes a zero to the last such word before the loop. So all rounds start from the same kind of state and cost the same. `price` is the most gas of one round. The checker proves it, and searches for a price only if the hint is missing.

In the text form an invariant is a string in ordinary notation, with several conditions separated by semicolons: `loop (y = x) invariant "y <= x; x < (y+1)*(y+1)" measure "y" bound 255 { … }`.

### Gas

`gas: {"max": N, "calls": k, "paths": p}`. `max` covers every path from PC 0 through the method, failures included. A slot counts as warm only after an access with the same symbolic key on that path, and an SSTORE costs 20,000 more than its access. A shared function is priced once for all arguments, so slots that depend on them count as cold in it. Loops count `bound` times and memory is charged once at its largest size. `calls` is the largest number of calls on any path, which need not be the dearest one, so 0 says that no path makes a call. When it is positive, the gas spent inside up to `k` callees comes on top. `max` is `null` with a reason in `why` if a loop has no numeric bound. The checker takes this for code that exists already, if `examples` has a call of the method that succeeds, or if it finds one. `build` refuses it.

These numbers come from a separate walk over the final bytes, not from the code generator. The differential tests send every transaction with exactly this much gas.

Calls through the identity precompile sometimes implement memory copies in old Vyper builds.
For these copies the importer budgets the same 2,600 gas account access bound as `symEcho`,
plus 15 gas and 3 per word. This conservative estimate covers a warm access too. It is a
proof budget, not a measurement of transaction gas.

### Aligned return buffers

An imported method can place its next store after a reply of unknown length `n`. The
memory checker follows up to eight word-alignment masks back to the same symbolic root.
It proves each addition cannot wrap and charges up to 31 bytes lost per mask. For
`A(x) = x & (2^256 - 32)` this proves
`128 + A(63 + A(31 + n)) >= 160 + n`. The proof allows the next store immediately
after the reply. It gives no permission to overwrite even the last byte of the reply.

A separate condition concerns the upper limit on the free-memory pointer. The solc
0.8.26 IR build of `Purse` with 200 optimizer runs checks this pointer at PC 266,
before `RETURNDATACOPY` at PC 278. A callee paying for its own memory with less than
2^64 gas has `n < 2^42` by `Sound.length_short`. But `Open.Called.others` permits
a foreign reply of length 2^64 − 1 even when it could never pay for this much memory.
Then the pointer exceeds the limit and the bytecode reverts with `Panic(65)`.
The importer leaves the proof open. Shortening every reply in a range hint would
exclude a case covered by `Open.Guarantee`.

Run `lake env lean tests/CoreLength.lean` for the non-overlap tests, the paid-memory
bound and a witness in the open model. To compare compiler builds, run
`python3 scripts/test_core_import.py --all --prove 'Purse/'` and inspect each verdict.
