# Run an independent round

The [beta plan](../BETA.md#unseen-projects) asks a separate author for a share vault and a collateralized lending market after the engine is frozen. Both must build and verify with the frozen command-line tool, unchanged. This page is for the operator. The author gets the [brief](pair-brief.md) and needs no other page of the repository. The brief forbids limits that only help the tool, although the guide advises them for some quotients: the round has to show what Hence does with a specification that nobody has bent for it.

[The rounds so far](#the-rounds-so-far) are at the end of this page. The next one needs a new author and a new pair. The [runner](../untrusted/core_round.py) exists. The suite `round` of the [release gates](../BETA.md#release-gates) runs it on a pair that we wrote ourselves.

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
5. **Keep the files closed.** From the seal on they are only in the author's environment and in folders of the operator's own runs, where the reviewer reads them. Goals and logs of a proof count as files too. Nobody who repairs the engine gets them or learns where they are, and no message to several people names the place. For a repair they get names of methods, numbers of paths, costs, and small examples that take nothing from the pair. This holds until the project owner opens the pair as a regression test. If somebody else has read something, record who, what and when.
6. **Review.** Before running anything, check the projects against the assignment as described below.
7. **Run once.** Use the frozen archive on an isolated Linux machine. Keep the whole output directory, also after a failure.
8. **Publish** both projects, the logs and the verdict, including unsuccessful rounds.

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

## The rounds so far

Four pairs were written, each of them a share vault and a lending market with the results that every call should have. The first one was a trial, and parts of its vault and its market are among our [small tests](../tests/core/small): [WriteOff](../tests/core/small/WriteOff.hence), [Repayment](../tests/core/small/Repayment.hence), [InterestDue](../tests/core/small/InterestDue.hence) and [Covers](../tests/core/small/Covers.hence). The other three were sealed and reviewed before anything was built. For these three a second calculation, made without Hence, agreed with all expected results, and the review found all six specifications right.

| Pair | Author | Commit of the first run | Result of the first run | Unchanged on this release, `533e1899a` |
| --- | --- | --- | --- | --- |
| Trial, 440 calls | An AI model | `5276be175` | Vault verified, all of its calls agreed. **Market refused** | Both verify, all calls agree |
| Second pair, 420 calls | The same model again | `e6b08aa1d` | **Both refused** | Both verify, all calls agree |
| Third pair, 453 calls | An AI model of another vendor | `3a1acdc49` | **Both refused** | Both verify, all calls agree |
| Fourth pair, 505 calls | The model of the third pair, in a new session | `6e295e9ee` | **Both refused** | Not tried. On `108c356be` **both refused again** |

A run of a pair that we know already shows that a repair works. It does not show how Hence does with a contract that it has never seen. So only the first runs count for the verdict.

### The second pair

The vault had five open conditions after 350 seconds, the market four after 4,402. All nine are true. We repaired the causes in general, which led to `3a1acdc49`.

### The third pair

Both builds ended with five open conditions, the vault's after 463 seconds and the market's after 113.

* **A bound for each entry beside the sum.** The market has the line `invariant each a: Position, a.debt <= used` beside `invariant sum(Position.debt) = used`. It follows from the sum, but the engine compared only one entry with the sum and not two. All ten conditions were of this kind.
* **A surplus that a part cannot use up.** Behind it the vault had a second gap, in the line `assets > supply || started == 0`. When a saver leaves with a part of the shares and of the prize, some of the prize is left. The report names one open condition for each path, so this gap was hidden in the round.

After the round we took the four lines of these two kinds out of copies. The copies verified on the same commit, all 453 calls agreed, and `hence prove` proved the four lines on their own. That was a check, not a passed round:

```
// The vault
invariant each s: Saver, s.shares <= supply
invariant assets > supply || started == 0

// The market
invariant each a: Position, a.locked <= pledged
invariant each a: Position, a.debt <= used
```

`6e295e9ee` finds both proofs, so the lines can stay in a contract.

### The fourth pair

The run began at 01:50 UTC on 25 December 2026 and ended after 4,767 seconds. Neither contract was built, so none of the 505 calls was replayed.

* **The market was refused after 79 minutes, with one open condition.** On a path that succeeds the engine has to show that the specification accepts the call. It did not find this proof within Lean's limit of work. The report names no counterexample, and it does not say that the engine looked for one.
* **The vault was refused after two seconds, by a mistake in the compiler.** `require x == 0 else E(x)` ends with `cannot schedule the stack` if the method does not use `x` again. It is repaired since, with [small examples of our own](../tests/core/small/ZeroReported.hence).

The vault's first refusal hid more. After the round we wrote this one check in another form in a copy. The copy compiles, and is refused with six open conditions. Five of them are of a kind that we had listed as a limit, a comparison of two sums that holds entry by entry. The page that the author got did not name it yet. The sixth is an inequality with products and quotients.

**On `108c356be`, the candidate before this release, Hence refused both contracts again.** This was one try with the unchanged files, after repairs. The authors of the repairs had not seen the files, but worked from descriptions of the refusals and from small contracts that the reviewer wrote after the first run. The run ended after 2,401 seconds, and no call was replayed.

After that we compiled both contracts with the same archive, but without a proof, and replayed the 505 calls and 7 refused deployments on this bytecode. All gave the results that the author expected. That is a test and no proof, and Hence does not hand out such a package. After the second try we repaired the engine again, in the same way: the reviewer wrote small contracts, and the authors of the repairs have not seen the files. **We have not tried the pair on this release.** It is still closed, so this page does not describe the open conditions.

### What was not as this page wants it

For every sealed pair:

* The authors and the reviewer were AI models, not people. The reviewer has worked on this release.
* The records of the freezes are on our own machine only. They were not published before the rounds.
* The projects and the logs are not published yet.

For the trial there is no record of a review or of a second calculation.

The environment of the authors of the third and the fourth pair showed them one instruction about our own file storage. It has nothing to do with Hence, and they did not follow it.

For the second pair:

* It was very close to the trial pair, with nearly the same rules for losses and for the sale of a collateral. The engine had been repaired for just such formulas. So even a pass would have said little about a new protocol.
* The author was not fully separated from the project. Its environment showed it our development priorities, the titles of our private notes and those of five commits. Nothing in them was about the two contracts or the language. The author of the trial had the same.
* The reviewer was the same AI model as the author, so both could have misunderstood a rule in the same way.

For the third pair:

* The author worked with the guide and with `hence explain` of `e6b08aa1d`. After the files were sealed we repaired the engine, because the second pair had failed. The authors of the repairs had not seen the files. The reviewer had helped to narrow down one cause of that failure with small examples, the last of them written before reading the files.
* The vault states `supply > 0 || assets == 0`, as the vault of the second pair does. `e6b08aa1d` failed on that line there, and it would probably have failed on it here. After the repair it was not among the open conditions.
* The runs of the milestones were not yet repeated on `3a1acdc49` when the round began.
* After the runs on `3a1acdc49` and `6e295e9ee` an author of repairs got the files of the vault, because the reviewer named their place by mistake. A later commit no longer proved this vault, and the author looked for the reason. For that they ran one of its methods and read parts of its proof goals. The cause was a new rule of the prover, and we took it out again before the release commit. By then the pair was a regression, and it cannot say anything about new contracts any more.

For the fourth pair:

* The author worked with the guide and with `hence explain` of `3a1acdc49`. The engine was repaired while the author wrote and after the files were sealed, because the third pair had failed. The authors of the repairs had not seen the files.
* The reviewer had already read the files when writing small examples for the second gap of the third pair. The examples show that gap only, and nothing in them is from the fourth pair. The reviewer told nobody what is in it before the freeze.
* The runs of the milestones were not yet repeated on `6e295e9ee` when the round began.
