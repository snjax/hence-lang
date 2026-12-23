# Run an independent round

The [beta plan](../BETA.md#unseen-projects) asks a separate author for a share vault and a collateralized lending market after the engine is frozen. Both must build and verify with the frozen command-line tool, unchanged. This page is for the operator. The author gets the [brief](pair-brief.md) and needs no other page of the repository.

**Pending.** The round cannot start yet, because the engine is not finished. The [runner](../untrusted/core_round.py) exists. It has only replayed contracts compiled by solc, returned by a stand-in for the engine.

## Before the round

- [ ] Every [milestone](../BETA.md#milestones) has passed, and the [Core suite](../untrusted/core_suite.py) is closed for changes.
- [ ] All release suites passed on the candidate commit.
- [ ] The [Core language](core-language.md) page describes everything the frozen parser accepts. Its examples and the text of the brief were checked with the frozen archive.
- [ ] No page listed in the brief still says "pending" about a feature the author may use.
- [ ] The runner accepted the [rehearsal pair](../tests/core/round) with the frozen archive, and rejected it after a change to one expected result.
- [ ] The author consented in writing to publication under the MIT licence, as asked in the [brief](pair-brief.md#permission-to-publish), or agreed on other terms with the project owner. Keep the statement with the public record.

## Order of events

1. **Freeze.** Record the clean candidate commit, the SHA-256 of the npm archive from `python3 -B untrusted/beta_ci.py archive`, and the runner revision. Keep the archive, `dist/checks/archive.json` and its logs. Publish or timestamp this record where neither side can change it.
2. **Commission.** Choose an author who has not worked on Hence or seen its code. Send the brief, the archive and its checksum. Record the date, the author's name or alias and any earlier contact.
3. **Answer questions in public only.** If the brief or the documentation is unclear, correct the public page and record the change. Do not discuss how to write the projects.
4. **Seal.** The author sends `SHA256SUMS` first. Add its SHA-256 to the public record, then accept the files and run `check`. If the author corrects a mistake of form, record the new digest next to the old one and compare the two versions.
5. **Review.** Before running anything, check the projects against the assignment as described below.
6. **Run once.** Use the frozen archive on an isolated Linux machine. Keep the whole output directory, also after a failure.
7. **Publish** both projects, the logs and the verdict, including unsuccessful rounds.

## Commands

The runner needs [Elan](https://lean-lang.org/install/), Node.js and the pinned Anvil. `check` reads the files and starts nothing.

```sh
python3 -B bench/toolchain.py --only anvil
python3 -B untrusted/core_round.py check SUBMISSION
python3 -B untrusted/core_round.py run SUBMISSION --sums-sha256 HASH \
  --candidate-commit COMMIT --archive hence.tgz --archive-sha256 HASH --out result
```

`SUBMISSION` holds `SHA256SUMS` and the two project directories. Take both hashes and the commit from the public record. `run` installs the archive, builds and verifies each project with `scripts/core.py` from it, and replays every history on Anvil. A method without external calls gets exactly its certified gas. The exit code is 0 if both projects passed, 3 if one did not, and 1 if the round could not run.

`result/report.json` states for each project one of these results:

| Result | Meaning |
| --- | --- |
| `passed` | Verified, and every history gave the expected results |
| `rejected` | The engine rejected the project. The report shows the open conditions |
| `different` | Verified, but a history gave another result. Either the specification or the expected result is wrong, or the engine has a soundness bug |
| `error` | The engine or the runner failed. Read the logs before deciding which |

It also lists the revert conditions and premises from the certificate, and the methods, events and errors that no history reached. A person has to read them. The runner does not check `properties.md`.

## Review the projects

A checksum shows that files did not change. It does not show who wrote them, when, or whether they are new. A person who did not write the engine reviews these points and signs the result:

* The projects follow the brief: real token transfers, any number of users, a calculated least or greatest amount, restricted actions.
* The economic rules are not copies of an example in this repository or of an earlier pair.
* The claims in `properties.md` are meaningful. A sum of two fields that never change is not a useful property of a market.
* Solvency and share value follow from the specification, not only from the text.
* Limits serve the protocol. A cap without a reason in `README.md` is a question for the author.
* The expected results agree with a second calculation, made without Hence.

## Decide the result

| What happened | Verdict |
| --- | --- |
| Both projects build and verify, all expected results agree, and the revert conditions match `README.md` | The round passed |
| The specification contradicts itself or is ambiguous, and the tool shows a call that proves it | The author may correct it once. Publish both versions. The candidate stays |
| The specification is correct, and the tool rejects it, runs out of time or needs another option than the brief names | The round failed |
| The language cannot express a rule of the protocol | The round failed, unless the rule is listed as [outside the beta](../BETA.md#outside-the-beta) |
| The package verifies, but a replayed call gives another result than the specification requires | The round failed. Treat it as a soundness bug and stop the release |
| The runner or the machine failed | Correct the runner, record the change and repeat the run with the same files and archive |

Any change to the compiler, the verifier or the language starts a new candidate and needs a new pair from an author who has not seen the old one. The old pair becomes a regression test.

## Rehearse with the Auto runner

The runner pins two directories, then checks them with a separately pinned npm archive. It can also reproduce the third known pair. The rest of this page describes this runner as it works in alpha.3.

### Prepare the data

Each directory contains exactly three ordinary files, with direct paths and no links. Use the same format as [GrainReserve](../tests/auto/holdout-3/GrainReserve) and [BondDesk](../tests/auto/holdout-3/BondDesk).

- `Name.hence` contains one Auto source with the indicated contract name. The CLI accepts up to 16 KiB here.
- `paths.json` supplies a creator, empty constructor arguments and a successful deployment-based path of 1–32 calls per entry, within 64 KiB. Each call lists the method name, sender and argument words. The last call must reach the named entry.
- `scenarios.json` supplies expected states, responses and receipts for independent deployments, within 1 MiB. Use exact decimal integers for all ABI words. The [history reader](../scripts/test_auto_holdouts.py) checks each state against the listed getters, including after reverts. Include each function, event and error in the expectations.

The JSON runner currently exercises zero-value calls, a zero-argument constructor, no-argument UInt getters and methods with an optional UInt return. Give the full signature in each history step, such as `"method":"deposit(uint256,address)"`, or just the method name if all arguments are UInt. Keep method names bare in `paths.json`. The runner checks one unindexed event per emitting call and expects a storage change for successful writes. For events and errors, give explicit static signatures such as `["OwnerOnly(address)", 65537]` or `["Issued(uint256,uint256)", 9, 16]`. The reader checks widths for `address`, `uint256` and `bool`. Empty error bytes use `"error": []`. The third pair also uses historical shorthand. These conventions describe this test harness. They do not change the Hence language.

The author selects both field lists. `--ratio` takes backing and shares, in order. The CLI proves that the ratio cannot decrease while supply remains positive and that zero supply is terminal. `--constant` takes the fields whose sum must remain unchanged in the market. For example, supply `--constant idle standby principal` for a three-term sum.

### Run the known projects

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

Here the values come from the local report. In a real round, take `commit`, `hash` and `pin` from the public record, not from the author or the machine that runs the check.

```bash
inputs=("${pair[@]}" --archive "$archive" --manifest "$evidence/pair.json" --manifest-sha256 "$pin")
python3 -B untrusted/pair_round.py validate "${inputs[@]}"
python3 -B bench/toolchain.py --only anvil
python3 -B untrusted/pair_round.py run "${inputs[@]}" --out "$evidence/run"
```

`validate` checks the sealed inputs without invoking npm, Lean or Anvil. `run` repeats those checks, installs a private copy of the pinned archive offline, and runs the CLI using a fresh cache. The archive is executable software. Approve its digest separately from anything the project author sends. Pass `--anvil /absolute/path/to/anvil` to reuse a previously downloaded binary. The runner verifies its pinned digest before installation. Use a fresh output directory outside both submissions.

### Interpret the results

For each project the CLI runs `explain`, proves the model alone, builds with `--engine auto --qualify --paths`, moves the package, independently verifies it with the same options and reuses the saved model proof via `prove --check --package`. The runner compares conformance records, byte hashes and entry witnesses and replays the scenarios on Cancun Anvil. Keep the input archive separately from the output tree. The tree contains copies of the submitted files, logs, Lean proofs, relocated packages and Anvil receipts.

The runner writes `report.json` only after both projects finish. Inspect the conformance scope and gas premises. The proofs concern admitted direct calls at fixed addresses. Anvil covers the supplied histories. The result `replay-passed` describes those checks. If either source already matches a committed holdout exactly, the report says `known-regression`. Otherwise it says `external-review-required`. Both report `authorAndTimingVerified: false`. The external review remains a separate release decision.
