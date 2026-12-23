# What the proof covers

Alpha.3 lets you check a property of the protocol before compiling it, then apply that proof to a specific implementation.

| Question | What to run | What the result means |
|---|---|---|
| Must accrued fees stay constant or increase? | `hence prove` on the source | The property follows from the permitted transitions, before any implementation exists. |
| Does this implementation follow those rules? | `hence verify` with the approved source and the package | The verifier checks a statement about these creation and runtime bytes under the selected profile's assumptions. |
| Does the property apply to these bytes? | `hence prove` with the same property and `--package` | For supported properties, the verifier checks the implementation again and connects its execution to the property. |

For example, the invariant in [Token](../examples/fixed/Token.hence) equates the sum of balances to the supply. A mint could increase both equally. [Proving that supply stays constant](cli.md#check-an-indexed-token) rules out that change. It still leaves open who may spend a balance.

For [Stable](no-arbitrage.md#check-actual-exchange-receipts), the round-trip theorem bounds aggregate token flows across a sequence of swaps. Applying it to a package requires the linked deployment, caller, gas and storage conditions. It does not exclude one trader profiting at another's expense.

## What to check

| Question | Where to look |
|---|---|
| Can an unknown selector reach a method? | Compare the generated ABI with the declared entry points. Auto and Fixed check dispatch. A fallback or receiver needs explicit support. |
| Can extra bytes change the result? | For a valid decoded request, Auto and Fixed check suffix independence at the same entry gas. Longer calldata can still increase transaction costs. |
| Can a write damage another balance? | Verify the storage representation and allowed writes. For two fields in one slot, the untouched field must retain its value. Check any assumptions that distinct keys occupy separate slots. |
| Can another contract observe a partial update? | Inspect the [callback policy](reentrancy-guide.md), including view methods. Check the installed code of any [linked peers](network.md). |
| Does a successful transfer deliver funds? | An ABI can describe a Boolean response. A claim about payment needs [evidence about the token](fixed.md). |

## Gas and reachability

After successful installation, [local Auto](conformance.md#from-creation-to-the-last-receipt) covers any finite sequence of direct calls to the deployed contract. A failed frame restores the logical state. A receipt can describe a revert or an exceptional halt, so check two further questions.

* **Can a method succeed?** `--cover` requires a successful path from deployment to each method. For a delegated transfer, the path can begin with approval. A witness establishes one example for that entry.
* **Can a correct request run out of gas?** `--gas` checks a sufficient creation budget and bounds for entered frames. Under the stated conditions and budget, the implementation must deliver the specified outcome. This can include a typed error. The indexed profile also permits a [capacity failure](conformance.md#indexed-storage) with rollback.

Use `--qualify` for both checks on local Auto. Read the [conformance record](conformance.md#reading-an-auto-conformance-record) for `proved`, `conditional` and `open` checks. Frame bounds exclude transaction overhead and apply before refunds. [Receipt measurements](gas.md#independent-gas-targets) answer a different question about actual cost on a specific workload.

## Linked contracts

A Fixed method can require a token to return `true`. To conclude that a transfer occurred, check the [peer contract](fixed.md#external-calls-and-trust), its installed code and state, and the [callback policy](reentrancy-guide.md). Confirm that the theorem covers the whole sequence you intend to run, including any direct calls to the peer.

For [Market and ThreePool](../scripts/hence.md#multi-file-protocols), inspect each report's method coverage and assumptions. With a supplied journal, `--cover` checks successful examples of the pool entries. Replaying a journal cannot establish all possible histories. [Alpha.3 coverage](status.md) summarizes the profiles.

## Test a bad implementation

In the [four DeFi cases](incidents.md#run-the-checks), the test compiles a faulty version of each contract and checks its bytecode against the original specification. To test a change to a single bytecode operand, use the rounding example below.

Run the bundled [exact-output example](amm.md#exactout-in-hence).

```sh
hence demo exact-out
```

Lean first checks the generated runtime. The test then changes the scale and, in a separate build, swaps the two output words. A narrower fixture tests two more faults by replacing the rounding adjustment `WAD - 1` with zero and with `WAD`. Look for four lines ending in `rejected by Lean`. From a source checkout, use `python3 scripts/test_exact_out.py --gas` to replay the verified contract and both rounding faults on Anvil.

## Trust modes

| Mode | Additional dependency |
|---|---|
| Kernel | Standard Lean axioms and kernel checking |
| `--trust native` | Lean's native evaluation path |
| `--trust z3` | The solver, its input translation and the enabled evaluation path |
| `--trust cvc5` | The solver, its input translation and the enabled evaluation path |

The default policy permits only Lean’s standard axioms. Some profiles require an explicit trust mode. The separate `--smt` option supplies optimization hints without granting a solver authority to prove a claim.

Review the specification and the verifier that constructs the statement. Bytecode claims also depend on the Cancun EVM model. Inspect tool versions, package hashes and any `trust.json` or `assumptions.json`. Use trusted Lean files and a trusted checkout. Lean imports can execute code.

## Limits of the alpha

The compiler may fail to find an implementation or a proof. The guarantees apply only to the profile and assumptions checked. Approval of a valid program can still be a mistake if the specification permits the wrong outcome. For example, a correct swap formula says nothing about how a reward contract values the resulting LP tokens. See [PancakeBunny](amm.md#pancakebunny).

The alpha is intended for local evaluation. The Balancer and PancakeBunny case studies have no full-protocol certificates. Benchmark results compare specific histories. They do not prove general equivalence of implementations or the safety of a live deployment.
