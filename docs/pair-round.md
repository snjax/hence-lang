# Run an independent Auto round

The [beta generality check](../BETA.md#independent-specifications) asks a separate author for a share vault and a collateralized lending market after the engine is frozen. The [runner](../untrusted/pair_round.py) checks two external directories without adding their files to Git. It can also reproduce the third known pair.

## Record the order outside the runner

1. The release operator records a clean candidate commit and SHA-256 of the exact npm archive from `python3 -B untrusted/beta_ci.py archive`. Keep the archive, `dist/checks/archive.json`, its logs and the runner revision. Publish or timestamp this record independently before commissioning the pair.
2. A separate author works from public documentation, chooses the two specifications, expected outcomes and economic observables, and freezes them before running Hence. Record the author's identity and the manifest digest in that same external record.
3. The operator compares both pins against that record and runs the installed CLI on an isolated Linux worker. Retain failures as well as successes. A compiler fix starts a new candidate with a new pair. Earlier inputs become regressions.

A local checksum cannot establish authorship, timing or substantive novelty. Review the projects and theorem fields against the assignment. In particular, check that the collateral constraint and vault accounting are meaningful. Two constant fields alone could satisfy a conservation property.

## Prepare the data

Each directory contains exactly three ordinary files, with direct paths and no links. Use the same format as [GrainReserve](../tests/auto/holdout-3/GrainReserve) and [BondDesk](../tests/auto/holdout-3/BondDesk).

- `Name.hence` contains one Auto source with the indicated contract name. The CLI accepts up to 16 KiB here.
- `paths.json` supplies a creator, empty constructor arguments and a successful deployment-based path of 1–32 calls per entry, within 64 KiB. Each call lists the method name, sender and argument words. The last call must reach the named entry.
- `scenarios.json` supplies expected states, responses and receipts for independent deployments, within 1 MiB. Use exact decimal integers for all ABI words. The [history reader](../scripts/test_auto_holdouts.py) checks each state against the listed getters, including after reverts. Include each function, event and error in the expectations.

The JSON runner currently exercises zero-value calls, a zero-argument constructor, no-argument UInt getters and methods with an optional UInt return. Give the full signature in each history step, such as `"method":"deposit(uint256,address)"`, or just the method name if all arguments are UInt. Keep method names bare in `paths.json`. The runner checks one unindexed event per emitting call and expects a storage change for successful writes. For events and errors, give explicit static signatures such as `["OwnerOnly(address)", 65537]` or `["Issued(uint256,uint256)", 9, 16]`. The reader checks widths for `address`, `uint256` and `bool`. Empty error bytes use `"error": []`. The third pair also uses historical shorthand. These conventions describe this test harness. They do not change the Hence language.

The author selects both field lists. `--ratio` takes backing and shares, in order. The CLI proves that the ratio cannot decrease while supply remains positive and that zero supply is terminal. `--constant` takes the fields whose sum must remain unchanged in the market. For example, supply `--constant idle standby principal` for a three-term sum.

## Rehearse with known projects

Run the following in Bash from the runner checkout. For this local rehearsal only, read both identities from the candidate's saved archive report. Set `candidate` to the directory containing that run's `dist`.

```bash
set -eu
candidate=$PWD
evidence=$(mktemp -d)
read -r commit archive hash < <(python3 -B - "$candidate/dist" <<'PY'
import json, pathlib, sys
dist = pathlib.Path(sys.argv[1])
data = json.loads((dist / "checks/archive.json").read_text())
assert data["status"] == "passed" and not data["source"]["dirty"]
print(data["source"]["commit"], dist / data["archive"]["name"], data["archive"]["sha256"])
PY
)
vault=$PWD/tests/auto/holdout-3/GrainReserve
market=$PWD/tests/auto/holdout-3/BondDesk
pair=(--candidate-commit "$commit" --archive-sha256 "$hash" --vault "$vault" --market "$market")
python3 -B untrusted/pair_round.py freeze "${pair[@]}" \
  --ratio sacks slips --constant floatCash principal > "$evidence/pair.json"
pin=$(sha256sum "$evidence/pair.json" | cut -d' ' -f1)
printf 'Keep %s with manifest SHA-256 %s\n' "$evidence" "$pin"
```

For an independent run, use the externally approved `commit` and `hash`, the submitted directories and the author's field choices above. The author only needs these values to produce `pair.json`. The operator takes `pin` from the independent record and supplies the archive path.

```bash
inputs=("${pair[@]}" --archive "$archive" --manifest "$evidence/pair.json" --manifest-sha256 "$pin")
python3 -B untrusted/pair_round.py validate "${inputs[@]}"
python3 -B bench/toolchain.py --only anvil
python3 -B untrusted/pair_round.py run "${inputs[@]}" --out "$evidence/run"
```

`validate` checks the sealed inputs without invoking npm, Lean or Anvil. `run` repeats those checks, installs a private copy of the pinned archive offline, and runs the CLI using a fresh cache. The archive is executable software. Approve its digest separately from anything the project author sends. Pass `--anvil /absolute/path/to/anvil` to reuse a previously downloaded binary. The runner verifies its pinned digest before installation. Use a fresh output directory outside both submissions.

## Interpret the results

For each project the CLI runs `explain`, proves the model alone, builds with `--engine auto --qualify --paths`, moves the package, independently verifies it with the same options and reuses the saved model proof via `prove --check --package`. The runner compares conformance records, byte hashes and entry witnesses and replays the scenarios on Cancun Anvil. Keep the input archive separately from the output tree. The tree contains copies of the submitted files, logs, Lean proofs, relocated packages and Anvil receipts.

The runner writes `report.json` only after both projects finish. Inspect the conformance scope and gas premises. The proofs concern admitted direct calls at fixed addresses. Anvil covers the supplied histories. The result `replay-passed` describes those checks. If either source already matches a committed holdout exactly, the report says `known-regression`. Otherwise it says `external-review-required`. Both report `authorAndTimingVerified: false`. The external review remains a separate release decision.
