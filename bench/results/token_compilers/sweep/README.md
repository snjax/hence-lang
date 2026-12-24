# How the profile changes the Token gas

On the [47 requests](../strict/requests.json), the best of the 64 settings Fixed gave **1 630 901 Gas for Deployment and Calls**. Building p03 with 20% prediction of zero translations and methods frequencies from the same history saves 2 420 relative to p02 with equal weights. It is still inferior to Solar on 11 634 and Lithe on 1 167 gas. Weights were selected on the same sample on which the result was measured. Winning on another load is unknown.

| On receipts Anvil Cancun | Fixed p03 | Solar v50 | Lithe v37 | solc v48 |
| --- | ---: | ---: | ---: | ---: |
| Deployment | 206 046 | 200 221 | 208 818 | 274 314 |
| 9 reads | 215 715 | 214 788 | 215 274 | 216 131 |
| 13 transfer | 374 897 | 374 005 | 374 066 | 377 603 |
| 7 approve | 281 741 | 280 663 | 281 048 | 281 524 |
| 18 transferFrom | 552 502 | 549 590 | 550 528 | 555 251 |
| 47 calls | 1 424 855 | 1 419 046 | 1 420 916 | 1 430 509 |
| Totally. | 1 630 901 | 1 619 267 | 1 629 734 | 1 704 823 |

Each column shows one assembly with a minimum sum. Reference prices are taken from [stringent](../strict/gas.tsv) with STATICCALL verification. If you choose only on the call price, the first Fixed becomes p08 with the result 1 424 497. It saves an additional 358 for 47 calls with an additional 30 274 for deployment. The minimum calls for Solar v56, Lithe v37 and solc v57 were 1 418 290, 1 420 916 and 1 427 344, respectively.

## How you chose

The [All settings](settings.tsv) combines eight `--expected-calls` values, two zero translation predictions, and four sets of method weights. For p03, 47, 100, 500 or 1 000 calls and any of the three weighted profiles are suitable. The execution code for p02 and p03 is 499 bytes. The reshuffle of selector checks brought the `transferFrom` and `transfer` forward. This saves 1 958 and 572 gas for the corresponding call groups, and 308 for `approve`. Reads went up on 418 gas.

At equal weights, `uniform` is used. The `self1` profile gives each method its actual frequency. Of the 31 transfers, seven transfer calls are self-funded, four are successful, and three are unsuccessful. The `self0` and `self8` profiles take these seven multiplier queries 0 and 8 into account when calculating method frequencies. For `transfer`, the weights 11 and 27 are obtained, for `transferFrom` 13 and 53. The compiler receives the total weights of the methods. All builds perform the same 47 queries in the same order.

In [separate-calculation](sensitivity.tsv), the same multipliers are applied to the receipts already measured. Only the lines with a factor of 1 reflect the real execution of the whole history. With both other multipliers, p03 retains the minimum at the total price among Fixed, and at 8, the minimum at the call price moves to p09. Recalculation ignores changes in state when reshuffling, deleting, or adding transactions.

## Repetition

[Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/token_profiles.py) finds ten different bytecode creation and execution pairs. For each, it independently runs `hence.py certify` with one of the equivalent predictions, checks all bytes, and checks for a matching hash of the history of responses, events, and states. [mainline](../README.md) applies, including the PairScope address pair area from 47 requests only and the Lean Native trust. The gas was measured experimentally. [Parameters and hashes](inputs.json) and [transaction costs](gas.tsv) are shown for each assembly.

From the root of this version of the repository with Lean and Python installed

```sh
python3 -B bench/toolchain.py
python3 -B bench/token_profiles.py --check --jobs 3
```

The `--write` option only updates the files in this series. To build p03, the next command with a free destination directory is enough.

```sh
python3 -B scripts/hence_alpha.py certify examples/fixed/Token.lean .work/TokenP03 \
  --engine fixed --trust native --allow-constructor-suffix --expected-calls 47 \
  --pair-scope bench/results/token_compilers/strict/requests.json \
  --zero-transfer-percent 20 --call-weight totalSupply=1 --call-weight balanceOf=3 \
  --call-weight allowance=5 --call-weight approve=7 --call-weight transfer=13 \
  --call-weight transferFrom=18
```
