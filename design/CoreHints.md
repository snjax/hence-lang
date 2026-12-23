# Core IR and checker hints

Interface between the untrusted backend (`backend/core/`) and the checker (`Hence/Core/`). Status: **draft 2**, matching the generated files. Nothing here is trusted. A wrong hint can only make a check fail.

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
| Arithmetic | `add sub mul div mod mulmod`, `mulhi a b` for the high word of a product, `muldiv a b d` and `divwide hi lo d` for a quotient known to fit |
| Comparison, bits | `lt gt le ge eq ne iszero slt sgt and or xor not shl shr byte` |
| Environment | `caller callvalue self timestamp selfbalance balance extcodesize` |
| Storage | `sload F[k…].field`, `sstore F[k…].field v`, and `tload`, `tstore` for transient families. Keys are logical. The IR never contains a slot |
| Memory | `array a[n]`, `aload a i`, `astore a i v`. Fixed size, zero initialized, one word per element |
| Control | `(x…) = if c { … yield v… } else { … yield w… }`, `(x…) = loop (v = init, …) invariant "…" measure "…" bound N { … break v… / continue v… }` |
| Interaction | `log Event(…)`, `(ok, size, r…) = call T.sig(args…) value v`, the same with `staticcall`, `(addr) = create Name(args…) value v` |
| Exit | `return v…`, `revert`, `revert Error(args…)`, `require c`, `require c else Error(args…)` |

`addmod`, `exp`, `sar` and `signextend` are absent because `Hence.EVM` gives them no semantics. The backend emits only opcodes the execution semantics supports.

## Hints file

`hints.json`, format `hence-core-hints/1`. PCs, offsets and gas are JSON integers. Words of any size may be integers or `"0x…"` strings. Unknown fields must be ignored.

```sh
python3 -m backend.core tests/core/Token.ir -o out     # creation.hex runtime.hex hints.json ir.json
```

| Field | Contents |
|---|---|
| `runtime`, `creation` | `{size, sha256}`. `creation` adds `{runtimeOffset, argsOffset}` |
| `layout`, `places` | The arguments of `Core.Package`, see below |
| `families`, `transient` | The same storage families in a readable form |
| `methods` | `{name, signature, selector, entry, line, gas}`. `entry` is the PC after dispatch |
| `idle` | Gas bound of every input that selects no method |
| `cuts` | Loop heads and joins |
| `loops` | Annotations of the loop heads |
| `calls` | `{pc, kind, signature, results, line}` for each CALL, STATICCALL and CREATE |
| `lines` | `[pc, line]` pairs mapping code to source lines, for reporting open conditions |
| `fail` | PC of the shared empty revert |

### Layout

`layout` is the `Storage.Layout` and `places` maps every table to a `Place`:

```json
{"entries": [{"direct": ["0x0"], "bits": 160},
             {"scalar": [1461501637330902918203684832716283019655932542976]},
             {"hashed": 0, "widths": [20, 32], "fields": 1}],
 "tagBytes": 12, "fieldBits": 0}
{"balance": {"entry": 0, "field": 0, "shift": 0, "bits": 256}}
```

The slot of a hashed field is `(2^161 ||| H(tag, keys…)) ^^^ field`. With a 12-byte tag the first key is an address sharing the tag's word. Every table has its own word unless packing is requested, so `shift` is zero and `bits` is 256 in certified builds.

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
* `kind` is `loop` or `join`. A join is optional and only prevents path explosion.
* Several cuts may share a PC in future versions, told apart by literals in `stack`.

### Expressions

A string is a variable, an integer is a literal and an array is an application.

| Sort | Heads |
|---|---|
| Atoms | `["arg", i]`, `["caller"]`, `["callvalue"]`, `["self"]`, `["timestamp"]`, `["load", family, keys, field]` |
| Word operations, modulo 2^256 | the names of the IR operations, such as `["add", x, y]` |
| Mathematics over `Nat` | `+ - * / % ^` and the functions `min max`. Subtraction truncates, as in Lean |
| Propositions | `<= < = != and or not =>` |

### Loops

```json
{"cut": "root/loop~13", "invariant": [["<=", "y~9", ["arg", 0]]],
 "measure": "y~9", "bound": 255,
 "solver": "newton"}
```

`measure` is a `Nat` expression over the cut variables that strictly decreases on every path back to the head. `bound` limits how often control returns to the head. `solver` optionally names a general theorem of `Hence/Core/Math`.

In the text form an invariant is a string in ordinary notation, with several conditions separated by semicolons: `loop (y = x) invariant "y <= x; x < (y+1)*(y+1)" measure "y" bound 255 { … }`.

### Gas

`gas: {"max": N, "calls": k, "paths": p}`. `max` covers every path from PC 0 through the method, failures included. A slot counts as warm only after an access with the same symbolic key on that path, and an SSTORE costs 20,000 more than its access. Loops count `bound` times and memory is charged once at its largest size. When `calls` is positive, the gas spent inside `k` callees comes on top. `max` is `null` with a reason in `why` if a loop has no numeric bound.

These numbers come from a separate walk over the final bytes, not from the code generator. The differential tests send every transaction with exactly this much gas.
