# Schedule with input checks first

From the repository root, with the Lean toolchain and pinned Linux x86-64 tools, run

```sh
python3 bench/toolchain.py
LEAN_NUM_THREADS=2 python3 bench/schedule.py --forecast --inputs-first --check
```

Use `--write` to refresh only this directory. The [runner](https://github.com/snjax/hence-lang/blob/v0.1.0-alpha.3/bench/schedule.py)
moves the owner check in temporary copies of [Solidity](../../fixed_profile/Schedule.sol)
and [Lithe](../../fixed_profile/Schedule.lithe) to match the compiled Fixed order
in `schedule`. Each version checks the deadline, then the rate, then the owner,
then computes the price. The guarded references retain their transient locks.
All images must execute zero SLOADs for the three invalid inputs and one for a
nonowner with valid inputs. The other Schedule benchmarks keep the reference
owner check first.

[Summary](summary.tsv) selects one setting per compiler and policy by deployment
plus 18 mined transactions on Cancun Anvil. Both Fixed builds use the public
compiler with `--trust native`. The forecast sets `--call-weight current=1200`
without changing the number of calls. Lithe targets Prague. Six overflow
controls and the rejected deployment with ETH are excluded from the totals.

| Build | Deploy | 18 calls | Total |
| --- | ---: | ---: | ---: |
| Fixed default | 206,722 | 587,753 | 794,475 |
| Fixed forecast | 202,828 | 574,702 | 777,530 |
| Solar guarded | 207,553 | 574,440 | 781,993 |
| Lithe guarded | 212,077 | 575,459 | 787,536 |
| solc guarded | 244,042 | 577,803 | 821,845 |
| Solar local | 203,009 | 572,068 | 775,077 |
| Lithe local | 204,292 | 572,018 | 776,310 |
| solc local | 237,133 | 574,388 | 811,521 |

The forecast saves 4,463 gas against guarded Solar including deployment.
The calls alone cost 262 more. Successful reads save 409 and updates save 124,
while reverts cost 795 more. Without the transient guard Solar saves 2,453
overall against the forecast. [Per-call minima](calls.tsv) can use different
settings. TSV differences use Fixed default. [Raw data](measurements.json)
includes source and bytecode hashes, gas, storage reads and controls.
