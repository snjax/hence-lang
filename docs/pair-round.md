# Run an independent round

The [beta plan](../BETA.md#unseen-projects) asks a separate author for a share vault and a collateralized lending market after the engine is frozen. Both must build and verify with the frozen command-line tool, unchanged. This page is for the operator. The author gets the [brief](pair-brief.md) and needs no other page of the repository.

**Pending.** The round starts when every milestone has passed on the frozen engine. The [runner](../untrusted/core_round.py) exists. The suite `round` of the [release gates](../BETA.md#release-gates) runs it on a pair that we wrote ourselves.

## Before the round

- [ ] Every [milestone](../BETA.md#milestones) has passed, and the [Core suite](../untrusted/core_suite.py) is closed for changes.
- [ ] All release suites passed on the candidate commit.
- [ ] The [Core language](core-language.md) page describes everything the frozen parser accepts. Its examples and the text of the brief were checked with the frozen archive.
- [ ] No page listed in the brief still says "pending" about a feature the author may use.
- [ ] The runner accepted the [rehearsal pair](../tests/core/round) with the frozen archive, and rejected it after a change to one expected result: `python3 -B untrusted/core_round.py rehearse --archive hence.tgz`.
- [ ] The author consented in writing to publication under the MIT licence, as asked in the [brief](pair-brief.md#permission-to-publish), or agreed on other terms with the project owner. Keep the statement with the public record.

## Order of events

1. **Freeze.** Record the clean candidate commit, the SHA-256 of the npm archive from `python3 -B untrusted/beta_ci.py archive`, and the runner revision. Keep the archive, `dist/checks/archive.json` and its logs. Publish or timestamp this record where neither side can change it.
2. **Commission.** Choose an author who has not worked on Hence or seen its code. Send the brief, the archive and its checksum. Record the date, the author's name or alias and any earlier contact. An AI model works in a closed environment that holds only its own folder and the tool: no instructions, notes or history of the project or of the operator.
3. **Answer questions in public only.** If the brief or the documentation is unclear, correct the public page and record the change. Do not discuss how to write the projects.
4. **Seal.** The author sends `SHA256SUMS` first. Add its SHA-256 to the public record, then accept the files and run `check`. Look for private details too, such as names of machines and paths. If there are any, the author takes them out. If the author corrects a mistake of form, record the new digest next to the old one and compare the two versions.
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

`SUBMISSION` holds `SHA256SUMS` and the two project directories. Take both hashes and the commit from the public record. `run` installs the archive, builds and verifies each project with its `hence` command, and replays every history on Anvil. A method without external calls gets exactly its certified gas. The exit code is 0 if both projects passed, 3 if one did not, and 1 if the round could not run.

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
