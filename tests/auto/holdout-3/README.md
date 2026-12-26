# Independent Auto projects for candidate 3de372ba

These two specifications were written from public language and CLI documentation. The author has not run Hence on them. Neither project imports any other source. The target is local accounting on Cancun. Both contracts take a zero-argument constructor and use the deploying address as the settlement agent. Anyone can read the totals. The agent is responsible for custody, ownership records and actual transfers. No escrow token, oracle, interest clock or external payment is being certified.

## GrainReserve

A cooperative stores one grade of grain in a warehouse with space for 2,400 sacks. Its book holds 1,400 transferable participation slips, which the cooperative reuses after redemption. The operator opens one harvest with 119 sacks backing 70 slips. Full redemption ends that harvest permanently.

A subscriber requests an exact number of slips and supplies a maximum cost. Charge the ceiling of the requested fraction of inventory. For redemption, the operator receives the number of slips and a minimum payout. Pay the floor of their fraction of inventory. Both calculations use the totals at entry. Counts must be positive. The book limit and physical capacity apply independently. Each successful change emits one event giving the slip count and corresponding sacks, and returns the number of sacks.

The property uses the exact ratio of sacks to circulating slips. For entry totals A, S and exit totals B, T, require A × T ≤ B × S and preserve zero supply. This checks dilution across histories, including final closure. A nine-slip purchase costs ceil(9 × 119 / 70) = 16. Selling those nine back pays floor(9 × 135 / 79) = 15. The remaining 70 slips gain one sack in aggregate. The warehouse limit can bind before the book limit because redeeming 69 original slips leaves two sacks backing a single slip.

## BondDesk

A revolving market lends from a pool of 960 settlement credits to one borrowing syndicate. A separate instance can serve a different syndicate. A series of 1,760 bonds has a fixed par value of one credit per bond. The desk advances up to 60% of pledged par, including existing debt. These are the economic terms of this particular facility.

The agent can lodge additional collateral, draw a gross advance, or settle principal and release bonds together. A settlement may consist of either leg alone if the final margin is sufficient. A draw withholds a 1.5% origination fee rounded up, paid to an external servicer by the agent. It must leave a positive net advance. The borrower owes the gross amount. The funded event gives gross principal and fee, and the return value gives the net. Lodging and settling have empty successful return data.

The state rules cap capital and enforce coverage. The separate property asks whether liquid credits plus principal receivable stay exactly constant. The source cap alone would permit a loss. At 555 bonds the credit limit is 333. The fee on 333 is ceil(4.995) = 5, so the borrower receives 328 and the books show 627 liquid plus 333 receivable. Repaying 33 permits release of exactly 55 bonds. One more would leave only 499 against a debt of 300 and must revert atomically.

## Inputs and expected results

Each paths.json supplies one successful deployment-based path per ABI entry. Each scenarios.json contains independent histories, with a fresh deployment per history. Use zero value and sufficient gas. All numeric values are integers, including the full 256-bit input boundary. Preserve precision when reading JSON.

* Each row calls method with args. The sender defaults to creator. The state array gives the expected getter results in views order immediately after that call, even on failure.
* A return field means one uint256 result. Successful calls without that field return empty bytes. An event array gives the event name and each unindexed uint256 value. Absent event means no logs.
* An error array gives a revert with the named error and its arguments. An empty array means empty revert bytes. ClerkOnly and AgentOnly have one address argument. OutsideQuote carries one uint256. All other named errors have no arguments.
* GrainReserve has 11 successful and 12 reverting cases. BondDesk has 18 successful and 16 reverting cases. The scenario expectations and successful paths were cross-checked with rational arithmetic before hashing. These are test expectations, separate from any engine or chain results.

## Replay

Start in this directory with the installed candidate on PATH. The commands create an independent output directory for each run. The first property check is on the source. The final one reuses the saved model proof and binds it to the independently verified package. These commands use the default trust policy.

```sh
set -eu
sha256sum -c SHA256SUMS
out=$(mktemp -d)
printf 'Results in %s\n' "$out"

s=GrainReserve/GrainReserve.hence
p=GrainReserve/paths.json
hence explain "$s" --engine auto
hence prove "$s" --nondecreasing-ratio sacks slips --out "$out/GrainBacking.lean"
hence build "$s" "$out/GrainReserve" --qualify --paths "$p"
hence verify "$s" "$out/GrainReserve" --qualify --paths "$p"
hence prove "$s" --nondecreasing-ratio sacks slips --out "$out/GrainBacking.lean" --check --package "$out/GrainReserve"

s=BondDesk/BondDesk.hence
p=BondDesk/paths.json
hence explain "$s" --engine auto
hence prove "$s" --constant 'floatCash + principal' --out "$out/Capital.lean"
hence build "$s" "$out/BondDesk" --qualify --paths "$p"
hence verify "$s" "$out/BondDesk" --qualify --paths "$p"
hence prove "$s" --constant 'floatCash + principal' --out "$out/Capital.lean" --check --package "$out/BondDesk"
```

Run each project independently when recording failures. The CLI checks the supplied paths during qualification. The scenario files are separate receipt expectations for an EVM runner.

The two specifications have been rewritten since then, when the language became shorter. Their meaning is the same. `SHA256SUMS` belongs to the files that stand here. Commit a2329131a has the files as the author froze them.
