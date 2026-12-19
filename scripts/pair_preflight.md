# Checking allowance slots against the Fixed journal

Run from the root of the project with a trusted manifest and DSL source code. For `--proof`, specify the new file in your existing directory.

```sh
python3 scripts/pair_preflight.py examples/fixed/MarketReplay.json
python3 scripts/pair_preflight.py examples/fixed/PoolReplay.json \
  --proxy pool=examples/fixed/v2/SharePool.lean --proof PoolKeys.lean
lake env lean --trust=0 PoolKeys.lean
```

The first command checks the Market core and control logs separately. Both have three pairs for `coinX`, two for `coinY` and four for `shares`. The same slot number for different contracts is allowed. The second command checks two pairs in each of the Pool's three vaults. It decodes each request to the pool on both versions of ABI and checks the pairing, service slot version and `upgrade()` selector.

In the JSON report, select `histories[i].roles[role]`. `cells` lists the owner, permission recipient, slot number and all the calls that affect the pair. `tx` starts with one. `child=0` stands for root call, daughters numbered with one. `version` stands for ABI decoding starting from zero. The call can fit both versions. Verification takes into account bounces, successful child calls followed by parent reverts, and clearly discarded calls with `keep=false`.

In a conflict, the return code is 1. The `failures` will show conflicting pairs and calls, a busy backup slot, or a version with a selector intersection. For example, this command intentionally reserves one of the busy slots for `coinX` only.

```sh
python3 scripts/pair_preflight.py examples/fixed/PoolReplay.json \
  --reserve coinX=0x2f032a8f04207a03dd62637b7c8781250ccec862e7283865cc83bed7825e7a8b
python3 scripts/test_pair_preflight.py -v
```

## Boundaries of verification

For each deployment, you need a continuous JSONL log in the Fixed project format with one child call level. Both sides of the update should be included in one journal. For a proxy, hand over the original sender and the address of the proxy as the owner of the vault. Example Pool uses real-world pool queries to test the premises of two ABIs. The proxy update itself is not executed in this journal.

Lean checks `PairScope.check` and `PairProxy.protects` for the computed keys. On the `--proof` flag, it additionally checks and stores proof via `native_decide`. They refer to the specified requests and the area of pairs. The completeness of the log, its bytecode compliance, migration conditions, coverage of a clearly defined query area, and key sharing outside of that area require separate checks.
