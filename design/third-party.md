# Third-party files

This page lists the files in the repository and in the npm archive that come from other projects, with the terms found next to them. It records facts for a decision by the project owner and is not legal advice. It covers revision `f513b416`.

The list was checked in three ways. The Uniswap and Curve sources were compared byte for byte with the pinned upstream commits. Every tracked file, including compressed ones, was searched for 48-byte fragments of the four reference bytecodes. The npm archive was built from this revision and unpacked.

## Hence itself

* `package.json` says `UNLICENSED` and `private`. The repository has no licence file, and GitHub shows no licence. The repository is public.
* 48 Solidity files, a Yul file, two source templates and four scripts that generate Solidity carry the tag `SPDX-License-Identifier: MIT`. Three files in `experiment/uniswap` carry `GPL-3.0-only`.
* All commits have one author.

## Repository

### Curve 3pool: no licence granted

Source: [curvefi/curve-contract at 574f4402](https://github.com/curvefi/curve-contract/tree/574f44027d089de0eac765f5a74ea5ae96aba968). [LICENSE.3pool](../experiment/curve/LICENSE.3pool) is an exact copy of the licence in the root of that commit. It reserves all rights and grants "no license, right of reproduction or distribution". The headers of the two contracts grant nothing either. The upstream default branch has the same text today.

| Files in `experiment/` | Relation to upstream |
| --- | --- |
| `curve/StableSwap3Pool.vy`, `curve/CurveTokenV2.vy`, `curve/LICENSE.3pool` | Exact copies |
| `curve/baseline.init.hex`, `curve/baseline.runtime.hex`, `curve/token.init.hex` | Compiled from the exact copies |
| `curve/math.*.hex`, `curve/stack.*.hex`, `curve/init.hex`, `curve/runtime.hex` | Compiled from modified copies |
| `dispatch/curve.creation.hex`, `dispatch/curve.runtime.hex`, `ir/curve.creation.hex`, `ir/curve.runtime.hex`, `full/curve.creation.hex`, `full/curve.runtime.hex` | Later rewrites that still contain parts of the compiled code |
| `curve/swap.json`, `generated/Cases.lean` | Test data containing the compiled LP token |
| `curve/abi.json`, and `bench/results/history/curve_lp.abi.json` outside `experiment/` | Interfaces printed by the compiler |

### Uniswap V1: GPL-3.0

Source: [Uniswap/v1-contracts at c10c08d8](https://github.com/Uniswap/v1-contracts/tree/c10c08d81d6114f694baa8bd32f555a40f6264da). The licence text is kept as [LICENSE.md](../experiment/uniswap/upstream/LICENSE.md).

| Files in `experiment/` | Relation to upstream |
| --- | --- |
| `uniswap/upstream/uniswap_exchange.vy`, `exchange.txt`, `uniswap_exchange.json`, `LICENSE.md` | Exact copies |
| `uniswap/original.hex` | Runtime code left by deploying `exchange.txt` |
| `uniswap/Exchange.yul`, `uniswap/Exchange.yul.in` | Rewritten in Yul, marked as adapted and `GPL-3.0-only` |
| `uniswap/Fixture.sol` | Test contracts of this project, marked `GPL-3.0-only` |
| `uniswap/creation.hex`, `uniswap/runtime.hex`, `dispatch/uniswap.*.hex`, `ir/uniswap.*.hex` | Built from the Yul version |

### OpenZeppelin Contracts 5.4.0: MIT

`erc20/vendor/OpenZeppelin/` in `experiment/` holds five Solidity files and their [LICENSE](../experiment/erc20/vendor/OpenZeppelin/LICENSE). `erc20/reference.creation.hex` and `erc20/reference.runtime.hex` are compiled from them.

### Fonts: SIL Open Font License 1.1

`website/assets/manrope-latin.woff2` and `website/assets/plex-mono-latin.woff2`, each with its licence next to it.

### Files written here that follow another protocol

`examples/historical/*.hence`, `Hence/DSL/ThreePool/*.hence`, `Hence/ThreePool/` and similar modules describe the behavior and interfaces of Curve and Uniswap. The search found no copied bytecode in them. Whether such a description is a derived work is a legal question that this page does not answer.

## Npm archive

The archive holds `package.json`, `README.md`, `npm/README.md`, `npm/hence.cjs`, a checksum and `npm/engine.tar.gz`. The engine contains 4,582 files. Those from other projects are:

| Files in the engine | Origin | Licence | Text included |
| --- | --- | --- | --- |
| `experiment/uniswap/upstream/exchange.txt`, `uniswap_exchange.json`, `experiment/uniswap/original.hex` | Uniswap V1 | GPL-3.0 | **No.** `npm/pack.sh` excludes every `.md` file. The Vyper source is missing too |
| `experiment/curve/abi.json` | Curve 3pool | None granted | **No** |
| `python/` except `site-packages` | CPython 3.12.16 from python-build-standalone 20261215 | PSF-2.0 | Yes, `LICENSE.txt` |
| `python/lib/python3.12/lib-dynload/_dbm*.so` | Berkeley DB 6.0.19, linked in | Sleepycat | **No** |
| Other libraries linked into Python | OpenSSL 3.5.10 (Apache-2.0), libedit (BSD-3-Clause), libffi and expat (MIT), mpdecimal (BSD-2-Clause), uuid (BSD-3-Clause), bzip2, xz (0BSD), zlib, SQLite (public domain) | As listed | **No** |
| `site-packages/cvc5*` | cvc5 1.5.0 with MiniSat and Pythonic code | BSD-3-Clause, MIT | Yes |
| `site-packages/cvc5.libs/` | GMP and MPFR, libpoly | LGPL-3.0 | Yes |
| `site-packages/z3*` | Z3 5.5.0 | MIT | Yes, `Z3-LICENSE.txt` |

* Python and its libraries: the versions and licence names come from the [build metadata of the distribution](https://github.com/astral-sh/python-build-standalone/blob/20261215/pythonbuild/downloads.json). The full upstream archive carries the licence texts, and the smaller one used here does not.
* Berkeley DB: the same metadata calls 6.0.19 the last version under the Sleepycat licence. That licence asks for the source of software that uses the library. No Hence file imports `dbm`, `shelve` or `_dbm`.
* cvc5: this build reports that GLPK, CoCoA and Normaliz, its GPL options, are absent.
* The market and 3pool profiles copy the Uniswap and Curve files into their build directory. The market comparison also replays the original exchange. Auto and Fixed do not read these files.

The [alpha.3 prerelease](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3) already distributes these files. Its npm archive has the same gaps. Its source archive contains all repository files above, including the Curve sources.

Lean, solc, Vyper, Anvil and EVMLean are downloaded by the user or by the test scripts and are not included.
