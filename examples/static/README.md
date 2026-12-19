# Verified static calls

## One view

One declaration names the public method and the peer method. Both use the
same ABI signature. Bind the peer address separately with `--at`. Inputs are
zero to seven `UInt` parameters and the return is a single `uint256`.

```text
contract Weighted {
  external view weighted(x: UInt, y: UInt, scale: UInt) via Ratio certified
}
```

| Declaration | Proof | Result |
| --- | --- | --- |
| `via Asset` | ABI only | Every successful call returns a complete word obtained from a real static child. |
| `via Split assume result = quantity * basisPoints / 10000` | Explicit premise on successful remote answers | The returned word has this value under that premise. Availability remains open. |
| `via Ratio certified` | Source and bytecode proofs of a checked arithmetic contract | If those bytes are installed at the configured ordinary address, execution is total. Success is equivalent to an admitted request, enough gas in both frames, and a defined checked result. |

All three enforce the same wire checks. The adapter accepts a full ABI head
with an optional tail and zero call value. It forwards exactly the head.
A failing call or fewer than 32 bytes returned causes an empty revert if gas
permits. Longer successful returns supply the first word. The assumption
expression is used only in proofs. No extra on-chain arithmetic checks the
promise. The derived theorem `Standalone.assumed` requires `Assumes` as a
separate argument.

The linked version accepts `external checked` peers with the same contract
name, method name, arity and selector. Its result theorem uses the original
arguments and the peer's checked arithmetic semantics. The caller can
verify the package against the approved sources again without invoking the
optimizer.

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
python3 scripts/hence.py explain examples/static/Weighted.hence
python3 scripts/hence.py build examples/static/Supply.hence .work/Supply --at "$at"
python3 scripts/hence.py build examples/static/Estimated.hence .work/Estimated --at "$at"
python3 scripts/hence.py build examples/static/Weighted.hence .work/Weighted --at "$at" \
    --peer examples/checked/Ratio.hence
python3 scripts/hence.py verify examples/static/Weighted.hence .work/Weighted --at "$at" \
    --peer examples/checked/Ratio.hence

# Optional negative controls against the same delivery
python3 scripts/static_forward.py examples/static/Weighted.hence --at "$at" \
    --peer examples/checked/Ratio.hence --verify .work/Weighted --controls
```

`Certificate.lean` contains a reconstructed proof of both images for a
linked delivery. `peer-creation.hex`, `peer-runtime.hex`, `peer-plan.json`
and `peer-meter.json` describe the peer. Both creation prices use an empty
access list. Call costs are given by `StaticForward.result` together with
the actual child outcome or the verified peer's bill, including address
warmth, depth, EIP-150 forwarding and insufficient gas.

The scope is the repository's `World.Execution` model. An unsupported child
propagates as `none` exactly when that child was entered. The client is
proved for all gas budgets and arbitrary calldata even in this case.
`Refines.isolated` proves ledger preservation and the static flag on every
observed nested frame for all completed executions. Installation premises
describe the current ledger. The commands generate and verify packages
locally and do not deploy them.

## Use an approved peer build

Two valid builds of a checked expression can use different bytes and gas.
Pass both `--peer` and `--peer-package` to use a particular build. Repeat
both options when verifying the linked package.

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
python3 scripts/hence.py build examples/checked/Ratio.hence .work/Ratio
python3 scripts/hence.py build examples/static/Weighted.hence .work/Pinned --at "$at" \
    --peer examples/checked/Ratio.hence --peer-package .work/Ratio
python3 scripts/hence.py verify examples/static/Weighted.hence .work/Pinned --at "$at" \
    --peer examples/checked/Ratio.hence --peer-package .work/Ratio
```

The linker reads the peer's creation bytes, runtime, plan and meter directly.
It compares those four files byte for byte during verification. It reconstructs
the peer certificate from the approved source and the checked plan, checks
both ABIs against their own declarations and replays the combined proof.
This single-formula client requires a strict `checked` package. Extra files such as `trust.json`,
symbolic links and changes to the approved source or proof cause rejection.

With `--peer` alone the builder chooses a fresh compilation. The verifier
checks the included peer against the source, without comparing it to a separate
build. In either case the runtime theorem requires the verified bytes to be
installed at `--at`. These commands do not query chain state.

Run `python3 scripts/test_static_package.py` to compare two verified builds
of one source and check rejection of substitutions and incompatible policies.

## Several methods with independent assumptions

One client can forward calls of different widths to the same peer.
Choose the strength of the result claim for each method.

```text
contract Quotes {
  external view latest() via Market
  external view gross(amount: UInt, fee: UInt) via Market
    assume result = amount + fee
  external view net(amount: UInt, fee: UInt) via Market
}
```

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
client=examples/static/Quotes.hence
python3 scripts/hence.py explain "$client"
python3 scripts/hence.py build "$client" .work/Quotes --at "$at"
python3 scripts/hence.py verify "$client" .work/Quotes --at "$at"
cat .work/Quotes/assumptions.json
```

`assumptions.json` identifies the address, peer, signatures by selector,
parameter names and every explicit premise. Verification reconstructs it
from the approved source, checks the literal bytecode and creation price,
and replays the proof with the Lean kernel and `leanchecker`. The multi-view
profile supports distinct method names and selectors, zero through seven
`UInt` arguments per method and a single returned word. Methods of the same
arity share a block. An `assume` clause can change the theorem and report
without changing either bytecode image. A client that selects a certified peer
must mark every forwarded method `certified`.

The unconditional theorem `Proof.ViewRouter.Delivery.calls` describes each
eligible request under the repository's `World.Execution` semantics, given
the client runtime at an ordinary address. Its `Refines` result gives the
exact dispatch and child execution costs, response checks and isolation.
`Delivery.closed` covers locally invalid requests. Unsupported child
executions propagate as `none`. No claim is made about the availability
of the peer or the accuracy of its replies.

For `gross`, the additional `Delivery.conditional` theorem needs an explicit
`StaticForward.Assumes` hypothesis about the actual child reply. If the
peer returns a full word containing 68 for inputs 1 and 2, the client
returns 68 even though the declared sum is 3. This case is part of the
Anvil checks. Neither `latest` nor `net` receives a result equation.

```sh
python3 scripts/test_view_router.py
# Optional deployment, gas, reply, all-width and bytecode regressions
python3 scripts/test_view_router.py --anvil --wide --controls
```

## Read a certified scalar contract

Build the peer first. The client may expose any ordered subset of its
`external view` or `external pure` methods with up to seven `UInt` inputs
and one `uint256` result. Names and argument order must agree with the
peer. Parameter names can differ. A single view and methods of different
arities use the same checker. The peer can also have state and writes.
The example leaves the peer's `book` method out of the client ABI.

```text
contract LimitsView {
  external view remaining(amount: UInt) via Limits certified
  external view available() via Limits certified
}
```

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
peer=examples/static/Limits.hence
client=examples/static/LimitsView.hence
python3 scripts/hence.py build "$peer" .work/Limits
python3 scripts/hence.py build "$client" .work/LimitsView --at "$at" \
    --peer "$peer" --peer-package .work/Limits
python3 scripts/hence.py verify "$client" .work/LimitsView --at "$at" \
    --peer "$peer" --peer-package .work/Limits
cat .work/LimitsView/assumptions.json
```

With Anvil installed, run the optional transaction and mutation checks.

```sh
python3 scripts/test_view_link.py --anvil --controls --wide
```

Client build and verification require the exact `auto` package and
the approved source. Strict kernel replay is the default. For a peer built
with `--trust native`, `--trust z3` or `--trust cvc5`, pass that same option
to both client commands. The linked `trust.json` reports the actual extra
dependencies of the delivery theorem. A different policy fails verification.
The linker reconstructs the peer proof, checks
the supplied files against it and replays both contracts together. The
delivery theorem pins both source files, both creation images, both
runtime images and the target address. The peer manifest only checks file
integrity. An independently elaborated Lean request checks both ABIs.
The `--controls` test changes a byte image in the required theorem while
retaining a valid certificate. Lean rejects this binding. The `--wide`
test repeats the build for a second contract with two binary methods
and a seven-argument method.

`Proof.ViewRouter.Linked.resolve` relates an eligible call to its actual
`STATICCALL` in `World.Execution`. On success the returned word is the
peer's DSL result with the same arguments and the client frame owner as
`msg.sender`. The execution covers arbitrary gas budgets. Depth limits,
rejections and insufficient gas can prevent success. The client locally
rejects calldata outside its public ABI, including hidden selectors.

The deployment assumptions in `assumptions.json` matter at each call.
An ordinary frame must execute the verified client. The target must hold
the pinned peer runtime, its storage must satisfy `IR.Auto.Good` for the
verified layout, and its transaction-original words must fit in 256 bits.
The peer creation theorem establishes `Good` on successful initialization.
The client does no on-chain code hash check. Replacing the target code or
using an incompatible storage layout invalidates the linked result claim.

The [compiler-only release](../../scripts/hence.md#reproduction-of-compiler-verification) also checks a generated `Matching` peer with two getters and a `Quotes` client using them in reverse order. This test checks that removing a used Z3 dependency from the linked `trust.json` causes rejection.

To exercise both peer and client trust records independently, run the following with the [pinned solver packages](../../scripts/hence.md#solver-trust).

```sh
python3 scripts/test_view_trust.py --trust z3 --controls
```

### Read state initialized from constructor arguments

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
peer=examples/auto/Initial.hence
python3 scripts/hence.py build "$peer" .work/Initial
cat > .work/Reader.hence <<'EOF'
contract Reader {
  external view heldNow() via Initial certified
}
EOF
python3 scripts/hence.py build .work/Reader.hence .work/Reader --at "$at" \
    --peer "$peer" --peer-package .work/Initial
python3 scripts/hence.py verify .work/Reader.hence .work/Reader --at "$at" \
    --peer "$peer" --peer-package .work/Initial
```

Deploy the peer by appending the constructor's ABI words to
`peer-creation.hex`. Here `amount` takes one 32-byte unsigned word.
The `constructor` entry in `assumptions.json` lists the word types and
total argument length, also for mixed `address` and `UInt` constructors.
Keep the original files unchanged for verification.

`Proof.ViewRouter.Versioned.history` covers any successful creation
at the target with a 160-bit sender, followed by any modeled peer
transactions. If the observed storage matches the last persistent state
in that history, the peer storage premise follows. The code and original
word conditions above still apply. The proof covers all argument values.
These commands do not verify a particular deployment on a chain.

Run `python3 scripts/test_view_constructor.py` for strict and native
replay, including rejection of altered creation bytes. Add `--anvil`
after installing the benchmark tools to exercise deployments, malformed
constructors, peer updates, reverts and the resulting nested reads.

## Several views of the same certified library

List the methods the client should expose. Public order can differ from the
peer ABI. In this example `PoolMath` implements four methods. Only two are
reachable through `SelectedMath`.

```text
contract SelectedMath {
  external view ratio(x: UInt, y: UInt) via PoolMath certified
  external view average(a: UInt, b: UInt) via PoolMath certified
}
```

```sh
at=0x5fbdb2315678afecb367f032d93f642f64180aa3
peer=examples/libraries/PoolMath.hence
client=examples/static/SelectedMath.hence
python3 scripts/library.py "$peer" --output .work/MathLibrary
python3 scripts/hence.py explain "$client"
python3 scripts/hence.py build "$client" .work/Selected --at "$at" \
    --peer "$peer" --peer-package .work/MathLibrary
python3 scripts/hence.py verify "$client" .work/Selected --at "$at" \
    --peer "$peer" --peer-package .work/MathLibrary
```

The library client accepts two through seventeen distinct methods of a
single pure library. Each function takes two `UInt` values and returns one
`uint256`. Methods must have the same name and signature at both ends. The
client needs the peer's bytecode certificate because it relies on the
proved 32-byte return width. ABI-only and assumed calls also support
[several methods with independent assumptions](#several-methods-with-independent-assumptions). The peer still has to fit the `scripts/library.py` expression
and code size limits. The short client creation header limits the runtime
to 255 bytes.

The `--peer-package` directory is optional. If supplied it must match a
strict library build, including every public and inlined method, even
methods hidden by the client. The verifier rebuilds the selected library
layout and proof from the approved source and compares the bytes,
prices, selectors, inlined fragments, certificates and ABIs. Use the
same compiler revision for this replay. One earlier certificate format
for linear dispatch is also supported. The linker and `library.py --check`
regenerate the old certificate and compare it byte for byte, then replay
the current proof for the same source and executable files. Neither
command executes proof text supplied by the peer. Arbitrary third-party library
builds and extra trust policies are outside this profile. Without
`--peer-package`, the verifier binds the embedded peer to `--peer` using
the layout recorded in `meter.json`.

`Proof.LibraryRouter.Delivery` binds the two creation proofs, the actual
runtime images, the ordered selector list and the following execution
results. The proofs use the repository's `World.Execution` semantics.

* With the client runtime installed at an ordinary address, a selector
  outside the list fails locally with no external observations. This
  holds even if the library is missing or changed.
* With the verified peer also installed at `--at`, the result is
  `LibraryRouter.report` for every frame and gas budget. The client
  requires zero call value and a complete 68-byte head. It discards any
  tail before its single shared `STATICCALL`. The report includes gas
  forwarding, depth, warm and cold access, reverts and exceptions.
* Each successful word is an admitted result of the peer's pure method
  and the client's declared view. Pinning a directory alone cannot
  establish which bytes are installed on a network.

Run `python3 scripts/test_library_forward.py` for build, verification and
negative controls. After `python3 bench/toolchain.py`, add `--anvil` to
check both deployments and the nested call traces. This covers warm and
cold gas costs, one gas below the successful budget, both
hidden selectors and one peer arithmetic rejection.
Add `--linear` to also compile a three-method library, check every method
in a different order, replay the previous certificate format and reject
an altered version.

## Cancun conformance run

The address in the example commands is the first CREATE address on the
pinned private Anvil. After checking those packages, run

```sh
python3 bench/toolchain.py
python3 bench/static_forward.py .work/Supply .work/Estimated .work/Weighted
```

The script creates both contracts on the local node, restoring an empty
snapshot before each pair. It measures deployment, cold and warm calls
and compares the nested call data, gas and return bytes to the client
rules. It includes every truncated input length and success with trailing
bytes. For certified mode the peer is the verified creation image.
The other modes use small test peers with response lengths of 0, 1, 31,
32, 33 and 64 bytes, a revert and an operation prohibited in static mode.
These peers exercise the unconditional ABI checks. Their answers need
not satisfy the conditional arithmetic promise in the assumed example.
