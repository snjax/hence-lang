# A no-arbitrage proof for Stable

Prove a no-arbitrage rule for a three-token pool from its specification alone. The proof covers any finite number of swaps, including fees and integer rounding.

Start with 10 A. Swap it for B, trade B for C and convert C back to A. Can you finish with more than 10 A by choosing the right amounts or repeating the cycle?

## Run the proof

With the installed CLI, copy the examples once with `hence examples`, then run

```sh
hence prove examples/pools/projects/FullStable.hence --no-round-trip --out .work/Flow.lean --engine alpha
```

In a separate copy of the source, change `fee * 2500` to `fee * 2000` and rerun with a new output path. Keep the original file and `.work/Flow.lean` together for the package check below.
Lean checks the edited specification. The theorem
`Hence.SourceClaim.noRoundTrip` binds the input bytes to the model and proves
[TokenFlow.NoRoundTrip](../Hence/DSL/TokenFlow.lean) for it. All finite
sequences of entries are quantified, including failed calls and views.
Only committed effects count. The proof checks the deployment header and
any explicit address pins. Constructor placement, gas and correspondence
to bytecode are separate claims checked by `hence verify`. See the
[pool guide](../examples/pools/projects/Guide.md) for supported edits.

### Check actual exchange receipts

```sh
pool=examples/pools/projects/FullStable.hence
hence build "$pool" .work/Stable --engine alpha
hence prove "$pool" --no-round-trip --out .work/Flow.lean --check --package .work/Stable --engine alpha
```

The second command compares the saved proof with the one reconstructed
from the approved source. It checks the package independently and projects any contiguous
interval of the deployment's receipts to committed model effects.
`Hence.SourceClaim.deployed` applies the theorem to the exact native token
amounts in those receipts. Empty intervals and reverted exchanges create
no fills. This covers the four-contract histories admitted by
`Stable.applicable`, including its deployment gas, caller and storage key
conditions. A trader can still profit at the expense of other traders.
The bound is aggregate and makes no assumption about external prices.

For a worked example on the original pool, [install the CLI](index.md#install-hence)
and run the bundled demo.

```sh
hence demo arbitrage
```

The command checks a Lean theorem and an example that satisfies its assumptions. It needs no EVM bytecode, RPC endpoint or token balances. The [example](../examples/pools/NoArbitrage.lean) starts with 10,000 of each token in the pool and spends the entire payout at each step.

| Swap | Paid | Received |
|---|---:|---:|
| A → B | 10 A | 9.995995 B |
| B → C | 9.995995 B | 9.991996 C |
| C → A | 9.991996 C | 9.988004194104307008 A |

The trader finishes even in B and C and loses **0.011995805895692992 A**. A has 18 decimals and B and C have six each. Look for this line in the output.

```text
A sent 10000000000000000000, A received 9988004194104307008 (base units)
```

## One curve, six swaps

Open [FullStable.hence](../examples/pools/projects/FullStable.hence). The pool defines liquidity by an equation. The same function sets a floor for the issued shares and prices every swap.

```hence
curve liquidity(x: UInt, y: UInt, z: UInt) = d {
  let w = 27*x*y*z
  5999*d*w + d^4 == 6000*(x+y+z)*w
}
invariant liquidity(coinA.reserve, coinB.reserve, coinC.reserve) >= shares
```

The reserves use a common scale. When all three hold 100 units each, the equation gives `d = 300`. Unequal reserves can give a root between integers. Hence compares the two sides of the polynomial at an integer candidate, so it never has to store a fractional root.

```hence
transition gross(x: UInt, y: UInt, z: UInt, dx: UInt) {
  require x > 0 && y > 0 && z > 0
  let d = min ? { d >= liquidity(x, y, z) }
  let dy = max ? { dy > 0 && liquidity(x+dx, y-dy, z) >= d }
  return dy
}
```

The first choice rounds the current liquidity level **up**. The second finds the largest positive output that keeps the pool at or above that level. Using just `shares` here would let a trader spend liquidity accumulated since the initial deposit. If no positive output works, the swap reverts.

The pool then splits the gross output. `unitOut` is the number of normalized units in one base unit of the output token.

```hence
let fee   = max ? { fee * 2500 <= dy }
let admin = max ? { admin * unitOut * 2 <= fee }
let paid  = max ? { paid * unitOut + fee <= dy }
require paid >= minimum
```

The fee is four basis points rounded down. The administrator receives at most half of that fee in whole token base units. The trader gets the largest whole payout the remaining amount covers. The pool keeps conversion remainders. [Priced.extrema](../Hence/DSL/Examples/StableExtrema.lean) proves these five choices for every valid quote, in all six directions.

This StableSwap example has a single initial liquidity provider, three linked tokens and fixed parameters. It covers the swap phase. Deposits after initialization and withdrawals are outside the model.

## What if the trader tries a different route?

**Every nonempty sequence of swaps in this pool costs traders at least one base unit of some token in aggregate.** If they recover at least as much B and C as they spent, that token must be A.

Here is the rule in [NoArbitrage.lean](../examples/pools/NoArbitrage.lean). Read `sent` and `received` from the traders’ side. `Journal` records the transfers that the [expanded Lean model](../Hence/DSL/Contracts/Stable.lean) allows between two pool states. Transfers inside a reverted call contribute zero.

```lean
theorem roundTrip {s t : State} {log : List Effect}
    (run : Journal s log t)
    (seeded : 0 < s (.scalar "shares"))
    (traded : log ≠ [])
    (repayB : sent log B ≤ received log B)
    (repayC : sent log C ≤ received log C) :
    received log A + 1 ≤ sent log A :=
  run.lossA seeded traded repayB repayC
```

The `+ 1` is one base unit, or 10⁻¹⁸ A. The last line applies [Journal.lossA](../Hence/DSL/Examples/StableCycle.lean), a theorem proved from the model. It adds no runtime check or new restriction on swaps.

Why is the inequality strict? A small trade can round the fee to zero. The [pricing proof](../Hence/DSL/Examples/StableSeparation.lean) handles that case too. Across any sequence with a swap, at least one pricing reserve must grow. Accrued admin fees cannot shrink. The [accounting identity](../Hence/DSL/Examples/StableCycle.lean) then forces traders to have paid more of that token than they received.

This result covers the swap phase of one pool after its initial deposit. If you make every trade in the sequence, the aggregate result is yours. With other participants, an individual trader can still profit at another trader’s expense. The theorem assigns no market prices and says nothing about trades on other venues.

## One specification, two proofs

Write the protocol as a **machine-readable whitepaper**. Specify the state, ABI, allowed transitions and assumptions about other contracts. An AI agent can generate and optimize the implementation and run the verifier. Reviewers can test the rules and challenge the assumptions directly.

1. **Does the design work?** Add a Certora-style rule as a separate theorem. Prove it for every behavior the specification permits. The no-arbitrage proof above only uses the model. For simpler properties, [`hence prove`](cli.md#prove-a-property-of-the-model) can generate a proof automatically.
2. **Does the code implement that design?** Prove that every supported execution of the actual bytes matches a permitted history, including the observations the theorem uses. For Stable, [checkedLifetime](../Hence/Stable/CycleVolume.lean) connects the result to the pool’s exchange logs and token transfers under the checked deployment, call, storage and gas assumptions.

To check the two stages independently from a [source checkout](..), run the first two commands for the model and the last one for the linked implementation.

```sh
lake build Hence.DSL.Examples.StableTriangle
lake env lean examples/pools/NoArbitrage.lean
lake build Hence.Stable.CycleVolume
```

### Try a stronger claim

Could you guarantee that every round trip loses **at least 1%** of A? For our 10 A trade, this would cap the payout at 9.9 A. Try checking that bound on the same route from the checkout.

```sh
lake env lean --stdin <<'LEAN'
import Hence.DSL.Examples.StableTriangle
open Hence.DSL.Examples.Stable
open Triangle
example : 100 * received trace 30 ≤ 99 * sent trace 30 := by decide +kernel
LEAN
```

Expect this command to fail. Lean computes both sides and proves the inequality false. The pool pays back more than 9.9 A. This one route refutes the stronger claim while satisfying the original theorem.

## What can you reuse?

Suppose an agent proposes three implementations and auditors specify eight economic properties. Checking every pair would take 24 separate proofs. With one shared specification, **3 conformance proofs + 8 model proofs = 11**. A fourth implementation needs one new conformance proof. A ninth property needs one new model proof.

For M builds and N properties, the number of independent proof obligations goes from **O(M × N) to O(M + N)** when every build preserves the same observations under the same assumptions. Solver time and proof size can vary. A property about gas, for example, needs a model that accounts for gas. A change to the fee rule can require new proofs on both sides.

Reviewers can focus their audit on the protocol rules, assumptions and theorem statements. They can test boundary cases such as a zero fee or a reverted transfer directly against the model. The agent that wrote the implementation stays outside the trusted base. The [verification infrastructure and trust mode](verification.md#trust-modes) still matter. Even perfect conformance will reproduce a mistake in the specification.
