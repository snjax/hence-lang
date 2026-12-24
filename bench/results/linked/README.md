# Pools after CREATE

[Stand.](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/linked_compare.py) starts every history on a clean Anvil 1.4.4 Cancun local area network. The first Anvil account deploys all tokens and pools in a row with nonce from zero. The tokens for all comparison participants are the same. The script compares the actual address, nonce, code, issue cost and event. There are no changes to code and storage via RPC.

In `bench/` sources, only the token address constants change before compilation. Settings match the [basic measurement](../../README.md). Solc 0.9.0 uses legacy and viaIR, Solar 0.3.1 gas and size modes, for both runs 1, 200, 10000 and 1000000. Lithe 0.7.0 receives the Prague target. Its execution on the Cancun is tested in the script paths. Total 17 settings. When the bytes of creation and execution match, the history is executed once for the entire group.

TSV shows the minima separately for each row of each compiler. A negative difference means a win over the best alternative. JSON saves all settings and SHA-256 generated source and bytecode. Gas is taken from `gasUsed`, with base transaction value, data and returns. Reads are also sent in transactions. Checks of status, token approvals and sample through `eth_call` are not included in the table.

For each step, the answer, order and arguments of the nested calls, events and state are compared. All methods check for calldata truncations, extra bytes, single-bit selector changes and non-zero ETH. Gas is measured on specific histories. Formal check of the package is performed by assembly commands. The comparison does not prove the equivalence of other implementations at all inputs.

## Stable

[On call.](stable.tsv) · [By settings.](stable.json) · [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/linked_stable.py)

Tokens A, B, C have 18, 6 and 6 decimal places and 10²⁴ minimum units. The pool is created for 457 779 gas against 459 603 in the nearest Solar variant. The proven version is cheaper in all 17 successful transactions and 13 failures. The smallest difference is 8 gases when reading reserves and fees.

In the first replenishment of 10⁹ lots, the third transfer is rejected, and the two previous debits of balances and final allowances are rolled back. After successful replenishment, six directions of exchange are checked with a minimum output per unit above the calculated and precisely according to the calculation. [Integer model](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/stable.py) computes both boundaries with binary search. After reading the state, three more exchanges with inputs 10²⁴ - 10¹² units B, 10²² units A and 10⁹ units C take place. Successful execution is checked for all three.

## V1 and Liquidity

[V1 on call](v1.tsv) · [V1 for settings](v1.json) · [Liquidity on call](liquidity.tsv) · [Liquidity on settings](liquidity.json) · [Script](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/linked_pair.py)

Both pools use two tokens with 18 characters. The first deposit is 20 and 37 tokens. Before it, the revert is checked if the second translation is refused. Directly enumerating another 17 of the minimum A units changes the pool balance and retains the reserve. For exchanges with fixed input and output, the scenario checks both sides of the exact price boundary.

In Liquidity, the owner replenishes the pool, transfers the shares to the second participant, and he withdraws his share. When another minimum share is issued, 2 minimum units of B are required, and 1 is returned upon repayment. After the last participant exits and the reopening of the 17 pool, A units remain above reserve.

| Profile | Runtime, byte | Minimum Solar | Creation, gas | Minimum Solar | Winning on successful calls | Winning on rejection |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| V1 | 852 | 885 | 237 510 | 244 682 | 10 from 10 | 11 from 11 |
| Liquidity | 1 512 | 1 525 | 380 119 | 383 061 | 18 from 18 | 18 from 18 |

Creating a V1 is cheaper than better tuning Solar to 7 172 gas, Liquidity to 2 942. When reading `reservesB()` and `totalShares()`, Liquidity has only 1 gas in front of Solar.

Compared to the [measurements](#how-to-repeat-the-initial-measurement), the generator saves on generating 18 586 gas from V1 and 21 397 from Liquidity. Now exchange methods use a common address loading code. Each `swap` became more expensive by 15 gas, each `buy` by 4. At `seed`, 27 gas is added to V1, and Liquidity 54. In V1, a direct loading of the address is saved for the second token. If the second transfer fails, this gives 66 293 gas against 66 310 at Lithe. When both addresses were loaded together, 66 320 was obtained.

## Reproduction from the root of the project

```sh
python3 bench/toolchain.py
sender=0xf39fd6e51aad88f6f4ce6ab8827279cfffb92266
python3 scripts/link_stable.py --sender "$sender" --out .work/LinkedStable
python3 bench/linked_compare.py .work/LinkedStable --check bench/results/linked
python3 scripts/link.py --sender "$sender" --profile V1 --output .work/LinkedV1
python3 bench/linked_compare.py .work/LinkedV1 --check bench/results/linked
python3 scripts/link.py --sender "$sender" --profile Liquidity --output .work/PoolLink
python3 bench/linked_compare.py .work/PoolLink --check bench/results/linked
```

If the tools are already installed, you can skip the first step. To save the new measurement to a separate directory, replace `--check bench/results/linked` with `--write .work/linked-gas`.

### How to Repeat the Initial Measurement

[Initial V1](initial/v1.tsv) · [Initial Liquidity](initial/liquidity.tsv)

In the `7682ce0cce9d7d05c428398c704c0a36e5cc96fc` revision, the generator repeated the 20-byte addresses of the tokens in different methods. V1 occupied 938 bytes, Liquidity 1 611 bytes. The creation cost 256 096 and 401 516 gas, respectively, the 11 414 and 18 455 more than the Solar minimum. To repeat the measurement, open this revision in a separate work tree and execute commands from the section above in it. In this revision, the original JSON with data from all compilers is also stored.

```sh
git worktree add --detach ../hence-initial-linked 7682ce0cce9d7d05c428398c704c0a36e5cc96fc
cd ../hence-initial-linked
```
