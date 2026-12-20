# What the proof covers

A successful verification ties the source you approved to specific creation and runtime bytes. The alpha models a subset of the Cancun EVM. Read the profile, theorem assumptions and trust mode with the result.

You can also [prove properties of the protocol](no-arbitrage.md#one-specification-two-proofs) before there is any bytecode. A model theorem applies to a build once its conformance proof covers the same assumptions and observations.

## What to check

| Question | Where to look |
|---|---|
| Can an unknown selector reach a method? | Compare the generated ABI with the declared entry points. Auto and Fixed check dispatch. A fallback or receiver needs explicit support. |
| Can extra bytes change the result? | For a valid decoded request, Auto and Fixed check suffix independence at the same entry gas. Longer calldata can still increase transaction costs. |
| Can a write damage another balance? | Verify the storage representation and allowed writes. For two fields in one slot, the untouched field must retain its value. Check any assumptions that distinct keys occupy separate slots. |
| Can another contract observe a partial update? | Inspect the [callback policy](reentrancy-guide.md), including view methods. Check the installed code of any [linked peers](network.md). |
| Does a successful transfer deliver funds? | An ABI can describe a Boolean response. A claim about payment needs [evidence about the token](fixed.md). |

## Test a bad implementation

Try the [four DeFi cases](incidents.md#run-the-checks) to compare implementations at the source level. To test a change to a single bytecode operand, use the rounding example below.

Run the bundled [exact-output example](amm.md#exactout-in-hence).

```sh
hence demo exact-out
```

Lean first verifies the 226-byte runtime. The test then changes the scale and, in a separate build, swaps the two output words. A narrower fixture tests two more faults by replacing the rounding adjustment `WAD - 1` with zero and with `WAD`. Look for four lines ending in `rejected by Lean`. From a source checkout, use `python3 scripts/test_exact_out.py --gas` to replay the verified contract and both rounding faults on Anvil.

## Trust modes

| Mode | Additional dependency |
|---|---|
| Kernel | Standard Lean axioms and kernel checking |
| `--trust native` | Lean's native evaluation path |
| `--trust z3` | The solver, its input translation and the enabled evaluation path |
| `--trust cvc5` | The solver, its input translation and the enabled evaluation path |

All modes rely on the specification, the EVM model and the verifier that constructs the statement. Review approved source, tool versions, package hashes and any `trust.json` or `assumptions.json`. Use trusted Lean files and a trusted checkout. Lean imports can execute code.

## Limits of the alpha

The compiler may fail to find an implementation or a proof. The guarantees apply only to the profile and assumptions checked. Approval of a valid program can still be a mistake if the specification permits the wrong outcome. For example, a correct swap formula says nothing about how a reward contract values the resulting LP tokens. See [PancakeBunny](amm.md#pancakebunny).

The alpha is intended for local evaluation. The Balancer and PancakeBunny case studies have no full-protocol certificates. Benchmark results compare specific histories. They do not prove general equivalence of implementations or the safety of a live deployment.
