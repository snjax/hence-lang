# Uniswap V1 LP fragment comparison

The [standalone LP component](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/backend/lp.py) provides nine methods from the historical [Uniswap V1 Exchange](../../../experiment/uniswap/README.md). The exchange also implements swaps, liquidity management, the factory setup and a payable fallback. This experiment measures only the nine shared methods. The smaller dispatch table, a different storage layout and constant metadata all contribute to the observed savings. **No deployment comparison is made.**

## Matching calls

These are aggregate receipt gas costs for three 28-call histories on private Cancun Anvil 1.4.4. The [individual transactions](gas.tsv) include calldata gas and capped refunds. Each row uses the same sender, contract address, call data and logical ledger in both trials. A negative delta means the fragment used less gas.

| Method | Successful | Reverted | LP fragment | V1 Exchange | Delta |
|---|---:|---:|---:|---:|---:|
| name | 3 | 0 | 63489 | 72993 | −9504 |
| symbol | 3 | 0 | 63489 | 73080 | −9591 |
| decimals | 3 | 0 | 63471 | 73167 | −9696 |
| totalSupply | 3 | 0 | 69771 | 73254 | −3483 |
| balanceOf | 9 | 0 | 212283 | 221436 | −9153 |
| allowance | 9 | 0 | 217053 | 227466 | −10413 |
| transfer | 9 | 6 | 464683 | 484039 | −19356 |
| approve | 15 | 0 | 570305 | 587000 | −16695 |
| transferFrom | 11 | 13 | 795048 | 829347 | −34299 |
| **All** | **65** | **19** | **2519592** | **2641782** | **−122190** |

The histories start from an issued supply of 10²⁴ split between two owners, the maximum uint256 held by one owner, and an empty ledger. They cover self-transfers, the zero address, replacement and exact depletion of an approval, zero amounts and failed requests. The maximum allowance decreases when spent. Even an owner acting through `transferFrom` needs approval. A successful delegated transfer emits only `Transfer`. The script checks both runtimes against an independent integer ledger, including raw return and revert bytes, status, logs and the absence of nested calls. It checks all tracked storage slots and getter results initially and after each transaction, including reverts.

Each transaction also runs as a separate `STATICCALL` probe from the same sender in the pre-state. The static column records 30 reads, 15 empty reverts for insufficient funds and 39 write violations. Four delegated transfers with sufficient funds and insufficient allowance attempt a write before checking the allowance. In a static frame these four calls hit the write prohibition. In a normal frame they revert with all balances restored. Probe costs are excluded.

## ABI differences

The historical ABI uses bytes32 for name and symbol, and uint256 for decimals. Both implementations use those types. For each method with arguments the script also makes three independent `eth_call` probes on each initial ledger. Both implementations reject the 15 requests with a dirty first address and the 15 carrying ETH. **All 15 requests missing the last argument differ.** V1 accepts them with a zero final word. The fragment enforces the minimum calldata length and returns an empty revert. These inputs are outside the matched gas totals. The [record](record.json) includes the raw responses, selectors, topics, input states, call sequence and artifact hashes. The comparison makes no claim of equivalence on arbitrary calldata or the full exchange.

## How to run

Install the [pinned tools](../../README.md) once, then run from the repository root.

```sh
python3 -B backend/lp.py --check
python3 -B bench/v1_lp.py --check
```

The [harness](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/v1_lp.py) verifies the upstream source, ABI and creation code against the pinned SHA-256 digests at [Uniswap/v1-contracts c10c08d](https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da). It checks the runtime returned by simulating the published creation code against the recorded exchange image. Each trial restores a common snapshot, installs one runtime with `anvil_setCode` and initializes LP fields directly with `anvil_setStorageAt`. No factory, ETH or token reserves, or history of liquidity additions is required. The chosen ledgers need not be reachable through exchange operations.

With `K(x,y) = keccak256(word(x) ++ word(y))`, V1 stores metadata at keys 0–2, supply at 3, balances at `K(4,owner)` and allowances at `K(K(5,owner),spender)`. The fragment stores supply at 1, balances at `2 + owner` and allowances at `2^161 OR K(owner,spender)`. Each trial checks key uniqueness over its finite scope. The [layout proof](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/Hence/LP/Layout.lean) states the separate assumption for allowance pairs.

To exercise an arbitrary finite LP ledger, supply JSON with balances and approval triples. Owners and spenders can be alice, bob, carol, pool, zero or explicit 20-byte hex addresses. The supply is the sum of balances. Every amount and the sum must fit uint256. The sequence of callers remains fixed. The custom run prints the table and keeps the published results intact.

```sh
echo '{"balances":{"alice":12,"bob":5,"0xffffffffffffffffffffffffffffffffffffffff":17},"allowances":[["alice","alice",4],["bob","pool",2]]}' > .work/lp-user.json
python3 -B bench/v1_lp.py --state .work/lp-user.json
```
