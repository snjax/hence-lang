# Rounding and future StableSwap users

[Pool.lean](Pool.lean) describes a variant of a three-coin pool with precise active reserves, fixed parameters, quotation and exchange with a given input. All six directions are available. The Fee remains in active reserves. Rounding residues and unsolicited transfers are accounted for separately. This is a new economic model. [Former specification](../full/Spec.lean) makes a symmetrical error and changes reserves by whole amounts.

[Liquidity.lean](Liquidity.lean) extends the model with deposits proportional to redemption and equity. For the basic theorem, see `mixedHistory`.

Running from the `experiment` catalog through `./rounding/verify.sh`. The script collects dependencies in `.work/rounding-build`, checks examples, and passes every theorem from that catalog to `#print axioms`. Standard `propext`, `Quot.sound`, `Classical.choice` are allowed. The full report is in `.work/rounding-audit.log`.

## What does the next user get?

Compare two executions of the same list of requests. In both versions of **own**, the next user’s payout is rounded off by a single policy. Only the previous balance is changed. Observations include the whole quote, the fact of execution or revert on `minOut`, the amount and movement of coins. The equality of all future observations is stronger than the one-sided demand that “no one gets worse.”

For the user, positive flow means receipt, negative flow means payment. The unit of each stream is equal to the atom of the corresponding token. For the ideal `p` stream and the real payment, `n` is given.

```text
n ∈ ℤ
n ≤ p < n + 1
active' = active − p
cash'   = cash − n
surplus = cash − active ≥ 0
```

So the entry is rounded up the module, the exit is down. For the exact whole input, the debit amount matches the request. The net payment includes the exact fee before rounding. Subtracting the separately rounded down fee can change the error sign. Checking the entire `m ≤ floor(p)` threshold is equivalent to `m ≤ p`. Even if `p` is smaller than an atom, with `minOut = 0`, a query in this policy can successfully yield zero. Protecting against such an outcome would require a separate rule for both models.

From the equations follows `surplus' − surplus = p − n ∈ [0, 1)`. In [Traces.lean](Traces.lean), the component inequality for the sum of flows, the monotony of the excess and the coverage of active reserves are proved. `anyCredits` allows arbitrary non-negative external credits before each step. They only change the actual cash register. In [Pool.lean](Pool.lean), theorems `historyExact`, `noInfluence`, and `covered` apply this approach to the pool. The price itself is calculated by `Book.atoms`. The excess is absent from the pricing arguments and does not entitle you to share.

## Shares and arbitrary alternations of transactions

The initial state contains positive reserves and a positive number of permanently blocked shares. The value of `S` indicates the exact total number of shares, and `T` is the integer number of shares in circulation. Always `T < S`. In this model, the deposit of any composition has a zero fee for input. When switching from `D` to `D'`, the ideal output is `m = S·D'/D − S`. The depositor is credited with `floor(m)`. If it receives zero or less than the minimum requested, the transition is rejected.

* `S` increases by `m`, and `T` by `floor(m)`. The fraction increases the blocked portion of `S−T`. `depthPerShare` proves that `D/S` is saved on accepted deposit.
* On redemption of `0 < n ≤ T`, the user is entitled to `n/S` of each active reserve. Both counters are reduced to `n`, all three real payouts are rounded down. In `assetsPerShare`, it is proved that the value of each reserve per share is preserved. `lockedHistory` proves that the blocked part never decreases.
* `mixedHistory` compares an arbitrary final history with enrollments to a reference history of the same queries without them. Entire quotes, statuses, share issues and all token settlements match. `mixedCovered` proves that the physical coverage of active reserves is maintained in any such alternation.

The rule of whole circulating rights and restrictions on them are included in both models. Compared to a world where you can spend a fractional share, the set of feasible requests will change. The number `T` serves as the general boundary of redemption. Verification of ownership of shares to a specific address is assumed to be external.

## Why a positive admission is not enough

The [Surplus.lean](Surplus.lean) is a family for any `Ann ≥ 1`. Let active reserves equal `(x, x+h, z)`, where all parameters are positive. The input of the `h` of the first coin gives exactly the `h` of the second to the fee. The endpoint is obtained by permutation of two coordinates, preserving [invariant StableSwap](https://docs.curve.finance/assets/pdf/whitepaper_stableswap.pdf#page=4).

If `δ > 0` is in the first active reserve, consider its own exact `D` for the new pool. With the same expected payment `h`, the amount of reserves is retained and the product of the first two is reduced by `hδ`. From the curve equation, it follows that the allowable payout is strictly less than `h`. The existence and uniqueness of the result are proved. For the `k` multiplier, which takes into account the fee and translation into atoms, for a total of `k·h = m`, the new payment after rounding is strictly less than `m`. The `minOut = m` threshold distinguishes between these states.

The source of such a remainder in the abstract model with a proportional redemption of half of the shares is the initial supply of `2n+1` atoms. After rounding, `n+1` remains instead of `n+1/2`. The relative difference is `1/(2n+1)`. Theorem `anyTolerance` combines this calculation and the comparison of exchanges for each `ε > 0` with unlimited reserves. Here you can select the first atom in normalized units equal to `10^12`, the input is a multiple of this number, and the second atom is equal to one. The remaining reserves are divided exactly when repaid. The theorem refers to the mathematical policy of including the remainder in the price. It does not establish the achievability of a particular history in a detailed contract.

There is a limit to the payment itself. If `0 < p < 1`, the single integer nonnegative payout in favor of the protocol is zero. Its relative error is 100% (`subAtom`). Permission to the internal state and quantum calculation with the user have different semantics.

## General proof for implementation

[direct-simulation](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-486.b.pdf) is being used. Specify the exact step of the `M` model, the discrete step of `C`, the projection of `π` observations, and the ratio of `R` representation. `π` clearly states what the user sees, including errors. For any related condition and any request required

```text
R(c, s) ∧ M(s, a) = (t, o) ∧ C(c, a) = (d, p)
    ⇒ R(d, t) ∧ p = π(o)
```

In `Refines`, both functions are total, failure is a type of result. If the specification allows for several implementation transitions, the obligation applies to each option. The `history` theorem elevates local proof to all finite histories. Any divergent finite prefix is thus excluded. For the non-deterministic model, it is necessary to formalize the transition choice separately.

The `compression` corollary provides a criterion for the suitability of the storage. If one machine state represents two ideal points, these points must give the same visible results at **sequel**. `mergeStep` extends this condition to the equality of the current response and the same condition for successors. If the interval crosses a significant boundary, you need to save information for clarification. It is impossible to add accuracy after irreversible data loss.

## Adaptive accuracy

For three coins with the sum `S`, the product `P` and `a = Ann` write the original polynomial as

```text
F(D) = U − V·D − D⁴
U = 27·a·P·S
V = 27·(a−1)·P
```

[Geometry.lean](Geometry.lean) associates the expression with `Curve.residual` from the previous experiment. To verify the payment of at least `t` substitute the test coordinates `x+h, y−t/k, z`. A negative balance immediately excludes payment. Subtract the initial equation from the trial. Fourth-degree members are downsizing. It remains to check `B−C·D ≥ 0`, where `B = ΔU`, `C = ΔV`.

1. We take the confirmed interval `[lo, hi]` for `D`, and if you have the same answer at the ends, we take it for the entire interval.
2. When we diverge, we use the strict monotony of `F` on the positive semi-axis. If `B/C > 0`, the sign `F(B/C)` determines the side from the root. It is enough to calculate `U·C⁴ − V·B·C³ − B⁴`. Sign `C`, zero coefficients and equality are taken into account explicitly.
3. The candidate `n` is valid if and only if the `n` boundary is crossed and `n+1` is not. The candidate generator can use any approximate algorithm.

[Boundary.lean](Boundary.lean) proves the criterion over real numbers. [Integer.lean](Integer.lean) has an executable function `certify` and an `certifyIff` proof for whole parameters on a general scale. The price of the atom payable to the `w = 1/k` fee is a whole. For example, with a multiplier `2499/2500`, coordinates and input can be multiplied by `2499`, and `w` can be taken equal to `2500·u`, where `u` is the initial normalized value of one atom of the output coin. An incorrect interval for `D` leads to an exact branch. Arithmetic uses integers of arbitrary length. There is no guarantee of rare access to an expensive branch at arbitrary entry points. General reception with a filter and an exact predicate is described in [Shevchuk](https://people.eecs.berkeley.edu/~jrs/jrspapers.html).

[Packing.lean](Packing.lean) verifies the proposed compact representation of a single coordinate.

| Bits | Value at the highest bit 0 |
|---|---|
| 0…235 | Lower boundary L at scale 2¹²⁸, 108 whole bits |
| 236…254 | Width W on the same scale |
| 255 | At one, the remaining 255 bits refer to the extended view. |

The interval is `[L, L+W] / 2^128`. The `W ≤ ε·L` rule guarantees a relative error of the lower estimate relative to the exact value, including the exact zero. `ambiguous` shows that even an arbitrarily small width relative to the value can hide the payout limit. For a fast branch, a proven answer is additionally required at the entire interval. Verification of the word, ranges and error boundary. Management of additional storage, receiving new intervals after each action and the price of access to memory are not modeled here.

## The boundary of the proven

* `Pool` stores the mathematical `Book` above R. A single exchange of rational coordinates can generate an irrational active reserve. An integer certificate of a single exchange does not encode the entire history. For clarification, you can save an exact expression or a reproducible history with a checked reference to the state. Their size and price can go up. The final representation of all achievable states with a proven `Refines` remains open.
* The proof relates to fixed funded requests, pool observations, and settlement results. External wallets, gas costs and third-party protocols are not included in the transition. A user planning to spend an uncollected fraction in the future has a different area of action available than in a world with infinitely divisible money.
* Outside of the model are the initial release from the empty state, the complete closure of the pool, the repayment in one coin, the fee for imbalance on the deposit, administrative conclusions and the behavior of external tokens. Any transaction that transfers the excess to an active reserve or changes the rights to it requires repeated proof. The overall protection of the historical Curve from all economic strategies is not established by this result.
