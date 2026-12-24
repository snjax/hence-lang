# Reuse of arguments after verification

[MarketGuard](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketGuard.json) includes `"optimization": "auto-guard"`. It expands the [Entry](../entry/README.md). The [MarketGuardTopic](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/examples/fixed/MarketGuardTopic.json) includes the same reception via `optimization.client.guardArgs` with the [Topic](../topic/README.md) Manager. Both dispatchers use frequencies from the first series. In the second series, the same bytes are performed. Both histories were available during development.

The client can leave the argument on the stack from the first `0 < n` check, including the combined `0 < n ≤ limit` check. This allows you to take the argument through DUP instead of PUSH and CALLDATALOAD after an external call. The compiler looks for at least three calls, taking into account the already filled memory of the request, the existing values on the stack and the limit DUP16. It maintains the check order and skips a shared record block where an extra word could prevent code sharing.

The compiler compares both layouts by deployment price and call forecast. If successful, he estimates a gain of 3 gases per argument. Prior to the second use of the argument, an additional DUP can make the revert more expensive. The exact results below are obtained from receipts.

## Cancun

| Image | Client, runtime byte | Deploy's four-star roles | Calls 1 | Amount 1 | Calls 2 | Amount 2 |
|---|---:|---:|---:|---:|---:|---:|
| MarketTopic | 916 | 899189 | 2832689 | 3731878 | 5387435 | 6286624 |
| MarketGuardTopic | 910 | 897893 | 2832657 | 3730550 | 5387411 | 6285304 |
| MarketEntry | 986 | 914313 | 2831639 | 3745952 | 5380830 | 6295143 |
| MarketGuard | 980 | 913017 | 2831607 | 3744624 | 5380806 | 6293823 |

With both dispatchers, the client became shorter by 6 bytes and saved 1296 gas when created. The token bytes in each pair are the same. The total savings in calls amounted to 32 gas in the first series and 24 in the second. In the first series, six early reverts went up by 3 gases each. On the successful `seed`, the savings were 6 gases, on the successful `addLiquidity` and `removeLiquidity` from 2 to 3. The rest of the methods haven't changed. Compare [first-line](gas.tsv) and [second](../holdout/guard/gas.tsv) with [Entry](../entry/gas.tsv) and [Entry in the second series](../holdout/entry/gas.tsv).

## Reproduction

In the [baseline](../README.md) environment from the root of the project

```sh
for image in MarketGuard MarketGuardTopic
do
  python3 -B scripts/hence_alpha.py build "examples/fixed/$image.json" ".work/$image" --engine project --trust native
  python3 -B bench/project_auto.py "$image" ".work/$image" --check
done
FIXED_ANVIL=1 python3 -B scripts/test_fixed_mixed_calls.py
```

Lean in native mode checks the delivery of two images and the exact end-series gas on 63 and 117 receipts, including 112 and 313 child calls. Anvil separately reproduces the observed histories and measurements. For the general theorem, the Linked.lean terms apply on deployment, activation, locality of direct inputs, coverage and key sharing. A separate test checks for the same reception on another API and for the wrong selector to reject.
