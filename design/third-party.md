# Third-party files

Hence's own code is under the [MIT licence](../LICENSE), Copyright (c) 2026 Hence contributors. **The MIT licence does not cover the files listed on this page.** They come from other projects, keep their own terms and notices, and are used here for research and comparison. This page records facts and is not legal advice.

The list was checked in three ways. The Uniswap and Curve sources were compared byte for byte with the pinned upstream commits. Every tracked file, including compressed ones, was searched for 48-byte fragments of the four reference bytecodes. The npm archive was built and unpacked.

Files of this project that carry an SPDX tag keep it: MIT in most Solidity files, and GPL-3.0-only in three files under `experiment/uniswap` that were adapted from Uniswap V1 or written for its tests.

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

`package.json` names the licence of Hence's own code, MIT, and the archive contains its text. The archive holds `package.json`, `LICENSE`, `README.md`, `npm/README.md`, `npm/hence.cjs`, a checksum and `npm/engine.tar.gz`. Files from other projects in the engine:

| Files in the engine | Origin | Licence | Text in the engine |
| --- | --- | --- | --- |
| `experiment/uniswap/upstream/exchange.txt`, `uniswap_exchange.json`, `experiment/uniswap/original.hex` | Uniswap V1 | GPL-3.0 | `LICENSE.md` in `upstream`. [SOURCE.txt](../experiment/uniswap/upstream/SOURCE.txt) points to the source code |
| `experiment/curve/abi.json` | Curve 3pool | None granted | `experiment/curve/LICENSE.3pool` |
| `python/` except `site-packages` | CPython 3.12.16 from python-build-standalone 20261215 | PSF-2.0 | `python/lib/python3.12/LICENSE.txt` |
| Libraries linked into Python | OpenSSL 3.5.10 (Apache-2.0), libedit (BSD-3-Clause), ncurses (X11), libffi and Expat (MIT), mpdecimal (BSD-2-Clause), libuuid (BSD-3-Clause), bzip2, XZ Utils (0BSD), zlib, SQLite (public domain) | As listed | [npm/licenses](../npm/licenses/INDEX.txt) |
| `site-packages/cvc5*` | cvc5 1.5.0 with MiniSat and Pythonic code | BSD-3-Clause, MIT | `cvc5-1.5.0.dist-info/licenses` |
| Libraries linked into cvc5 | CaDiCaL (MIT), SymFPU (BSD-3-Clause) | As listed | `npm/licenses` |
| `site-packages/cvc5.libs/` | GMP, MPFR and libpoly as separate shared libraries | LGPL-3.0 | `cvc5-1.5.0.dist-info/licenses` |
| `site-packages/z3*` | Z3 5.5.0 | MIT | `Z3-LICENSE.txt` |

* The versions and licence names of the Python libraries come from the [build metadata of the distribution](https://github.com/astral-sh/python-build-standalone/blob/20261215/pythonbuild/downloads.json).
* That distribution also contains a module linked with Berkeley DB 6.0.19 under the Sleepycat licence. Hence does not use it. `npm/pack.sh` leaves it out and stops if Berkeley DB appears in another file.
* This cvc5 build reports that GLPK, CoCoA and Normaliz, its GPL options, are absent.
* The market and 3pool profiles copy the Uniswap and Curve files into their build directory. The market comparison also replays the original exchange. Auto and Fixed do not read these files.

The npm archive of the [alpha.3 prerelease](https://github.com/snjax/hence-lang/releases/tag/v0.1.0-alpha.3) was built before these changes. It contains the Berkeley DB module and lacks the licence texts of Uniswap, Curve and the linked libraries.

Lean, solc, Vyper, Anvil and EVMLean are downloaded by the user or by the test scripts and are not included.
