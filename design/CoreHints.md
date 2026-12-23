# Core IR and checker hints

Interface between the untrusted backend (`backend/core/`) and the checker (`Hence/Core/`). Status: **draft 1**. Nothing here is trusted. A wrong hint can only make a check fail.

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

| Field | Contents |
|---|---|
| `runtime`, `creation` | `{size, sha256}`. `creation` adds `{runtimeOffset, argsOffset}` |
| `layout` | One entry per storage family, see below. `transient` has the same shape |
| `methods` | `{name, signature, selector, entry, gas}`. `entry` is the PC after dispatch |
| `cuts` | Symbolic states at the cut points |
| `loops` | Annotations, keyed by the cut of the loop head |
| `blocks` | Sorted PCs of all basic blocks, `{pc, end, kind}`. A navigation aid only |
| `lines` | `[pc, line]` pairs mapping code to source lines, for reporting open conditions |

### Layout

```json
{"name": "supply",  "class": "scalar", "slot": 0}
{"name": "balance", "class": "direct", "base": "0x1…0", "keyBits": 160}
{"name": "limit",   "class": "hashed", "tag": 0, "keys": ["address", "address"], "tagBytes": 12, "widths": [20, 32]}
```

Each entry also has `fields: [{name, offset, shift, bits}]`. A single whole word is `{"name": "", "offset": 0, "shift": 0, "bits": 256}`. Well-formedness is decidable: scalar slots and direct intervals `[base, base + 2^keyBits)` are pairwise disjoint and have bit 161 clear, hashed tags are distinct, and offsets are below a fixed small limit. The preimage is `tag` in `tagBytes` bytes followed by each key in its number of bytes, as in `Hence.Core.Storage.Layout`. With a 12-byte tag the first key is an address sharing the tag's word. The slot of a field is `(2^161 ||| H(…)) ^^^ offset`. A direct record adds `stride * offset` to its base.

### Cut points

```json
{"id": "draw.loop1", "pc": 212, "kind": "loop", "method": "draw",
 "vars": ["y", "prev"],
 "stack": ["y", ["arg", 0], "prev", 87],
 "memory": [[64, ["arg", 1]]], "msize": 96,
 "writes": [["quota", [["arg", 0], ["caller"]], "", "y"]],
 "logs": 0,
 "facts": [["<=", "y", ["arg", 1]]]}
```

* `kind` is `entry`, `loop`, `join`, `call` or `create`. A `join` is optional and only prevents path explosion.
* `vars` are universally quantified at the cut. **Each variable occurs bare in at least one position** of `stack` or `memory`, so an incoming path instantiates it by matching. No search is needed.
* `stack` lists the top first and is exact. `memory` lists known aligned words as `[offset, expr]`. Every other byte is unspecified. `msize` is an upper bound on the active memory in bytes.
* `writes` is the ordered list of storage writes since the method entry or since the last external call. `logs` counts the events emitted so far.
* `facts` are propositions that hold at the cut. The checker must prove them on every incoming path and may assume them on every outgoing one.
* Several cuts may share a PC if a literal in `stack`, such as a return address, tells them apart.

A `call` cut sits **at the CALL or STATICCALL opcode**. It adds `request: {kind, target, value, selector, args}` and `resume: {vars, stack, memory}` for the state at the following PC, where `success`, `returnSize` and `["reply", i]` are bound to the outcome.

### Expressions

A string is a variable, an integer is a literal and an array is an application.

| Sort | Heads |
|---|---|
| Atoms | `["arg", i]`, `["caller"]`, `["value"]`, `["self"]`, `["timestamp"]`, `["reply", i]`, `["load", family, keys, field]` for a value at method entry |
| Word operations, modulo 2^256 | the names of the IR operations, such as `["add", x, y]` |
| Mathematics over `Nat` | `+ - * / % ^ min max`. Subtraction truncates, as in Lean |
| Propositions | `<= < = != and or not =>` |

### Loops

```json
{"cut": "draw.loop1", "invariant": [["<=", "y", ["arg", 1]]],
 "measure": "y", "bound": 255,
 "solver": {"rule": "newton", "unknown": "y", "equation": ["…", "…"]}}
```

`measure` is a `Nat` expression over the cut variables that strictly decreases on every path back to the head. `bound` limits the number of iterations and may be an expression. `solver` is optional: it names a general theorem of `Hence/Core/Math` and its arguments.

### Gas

`gas: {"max": N, "segments": [{"from": cut, "to": cut, "gas": n}]}`. A segment is the most expensive path between two cuts, with every account and slot cold and without memory expansion. `max` adds the segments, multiplied by loop bounds, and the cost of the largest active memory once. A call adds `{"child": true}` to its segment, because the callee's own bound is a separate certificate.

## Worked example

The IR of `draw` above has no loop and no call. Its only cut is the entry, and three paths leave it.

```json
{"format": "hence-core-hints/1",
 "layout": [{"name": "quota", "class": "hashed", "tag": 0, "keys": ["address", "address"], "tagBytes": 12, "widths": [20, 32],
             "fields": [{"name": "", "offset": 0, "shift": 0, "bits": 256}]}],
 "methods": [{"name": "draw", "signature": "draw(address,uint256)", "selector": "0x4a03707c",
              "entry": 60, "gas": {"max": 5400, "segments": []}}],
 "cuts": [{"id": "draw", "pc": 60, "kind": "entry", "method": "draw", "vars": [],
           "stack": [], "memory": [], "msize": 0, "writes": [], "logs": 0, "facts": []}],
 "loops": []}
```

The PCs and gas in this example are illustrative. The checker derives the slot `2^161 ||| H(arg0, caller)` from the bytes, recognizes it through `layout`, and is left with three conditions: the unlimited path changes nothing, the limited path writes `q - amount` under `amount ≤ q`, and the revert path has `q ≠ 2^256 - 1` and `q < amount`.
