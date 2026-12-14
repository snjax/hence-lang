# Verified single-view adapters

One declaration names the public method and the peer method. Both use the
same ABI signature. Bind the peer address separately with `--at`. Inputs are
zero to seven `Nat` parameters and the return is a single `uint256`.

```text
contract Weighted {
  external view weighted(x: Nat, y: Nat, scale: Nat) via Ratio certified
}
```

| Declaration | Evidence | Result |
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
python3 scripts/fem.py explain examples/static/Weighted.fem
python3 scripts/fem.py build examples/static/Supply.fem .work/Supply --at "$at"
python3 scripts/fem.py build examples/static/Estimated.fem .work/Estimated --at "$at"
python3 scripts/fem.py build examples/static/Weighted.fem .work/Weighted --at "$at" \
    --peer examples/checked/Ratio.fem
python3 scripts/fem.py verify examples/static/Weighted.fem .work/Weighted --at "$at" \
    --peer examples/checked/Ratio.fem

# Optional negative controls against the same delivery
python3 scripts/static_forward.py examples/static/Weighted.fem --at "$at" \
    --peer examples/checked/Ratio.fem --verify .work/Weighted --controls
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
python3 scripts/fem.py build examples/checked/Ratio.fem .work/Ratio
python3 scripts/fem.py build examples/static/Weighted.fem .work/Pinned --at "$at" \
    --peer examples/checked/Ratio.fem --peer-package .work/Ratio
python3 scripts/fem.py verify examples/static/Weighted.fem .work/Pinned --at "$at" \
    --peer examples/checked/Ratio.fem --peer-package .work/Ratio
```

The linker reads the peer's creation bytes, runtime, plan and meter directly.
It compares those four files byte for byte during verification. It reconstructs
the peer certificate from the approved source and the checked plan, checks
both ABIs against their own declarations and replays the combined proof.
The peer must be a strict `checked` package. Extra files such as `trust.json`,
symbolic links and changes to the approved source or proof cause rejection.

With `--peer` alone the builder chooses a fresh compilation. The verifier
checks the included peer against the source, without comparing it to a separate
build. In either case the runtime theorem requires the verified bytes to be
installed at `--at`. These commands do not query chain state.

Run `python3 scripts/test_static_package.py` to compare two verified builds
of one source and check rejection of substitutions and incompatible policies.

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
