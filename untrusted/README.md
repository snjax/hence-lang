# Tests of the engine

Nothing here is trusted. These programs build packages, alter them and compare them with other implementations, to find mistakes in the compiler, in the checker and in the specifications.

| Program | What it does |
| --- | --- |
| [beta_ci.py](beta_ci.py) | Runs one suite of the [release gates](../BETA.md#release-gates), writes a report and reconciles all reports |
| [core_suite.py](core_suite.py) | Runs a milestone: builds its contracts, verifies them again elsewhere, and requires a rejection of every faulty variant. Its help describes the report of `hence` |
| [core_small.py](core_small.py) | Verifies the [smallest contracts](../tests/core/small) that show one step of the engine, and the [formulas](../tests/core/formulas) that most contracts use |
| [core_mutants.py](core_mutants.py) | Changes single instructions of a package. No change is proved if random calls find a difference. The reason for a rejection is only printed |
| [core_cases.py](core_cases.py) | Finds a recorded call for every expected revert and every changed source, before the engine can run the case |
| [core_round.py](core_round.py) | Builds and replays the projects of an [independent author](../docs/pair-round.md) with the frozen archive |

The `test_*` files test these programs with a stand-in for the engine.
