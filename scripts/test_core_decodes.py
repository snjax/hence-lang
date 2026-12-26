"""How old compilers read calldata and answers that are too short or have dirty bits: unchanged code, and every word that a source can say about it.

    python3 -B scripts/test_core_decodes.py [--jobs N]

solc up to 0.4 and Vyper up to 0.2 read missing bytes as zeros. solc up to 0.7 cuts an address to 160 bits. Later compilers refuse
both, but every Vyper reads missing arguments of the constructor as zeros. Vyper 0.2 checks its arguments, but takes a token's answer
of 2 as true. The builds are from tests/compiled: a counter, whose constructor has no arguments, a token, whose constructor has one,
a contract whose constructor writes that one into its code, and a vault, which calls a token. For each of them exactly one line `decodes ...` is true, and
with any other the package has to be refused.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import core

ROOT = Path(__file__).resolve().parents[1]
COMPILED = ROOT / "tests/compiled"
CALLS, CREATION = ("", "short", "wide", "short wide"), ("", "short", "short constructor")
ANSWERS = ("short", "wide answers", "short wide", "short wide answers")
BUILDS = [      # the build, the folder of the specification, the word that is true, and those that are tried
    ("Counter/solc-0.4.24-legacy-200", "solidity-0.5", "short wide", CALLS),
    ("Counter/solc-0.5.17-legacy-200", "solidity-0.5", "wide", CALLS),
    ("Counter/solc-0.8.36-legacy-200", "solidity-0.8", "", CALLS),
    ("Counter/vyper-0.2.16-legacy-gas", "vyper-0.4", "short", CALLS),
    ("Token/solc-0.8.36-legacy-200", "solidity-0.8", "", CREATION),
    ("Token/vyper-0.2.16-legacy-gas", "vyper-0.2", "short", CREATION),
    ("Token/vyper-0.4.3-legacy-gas", "vyper-0.4", "short constructor", CREATION),
    # The constructor writes the fee behind the code, from an argument that may be missing.
    ("Owned/vyper-0.4.3-legacy-gas", "vyper-0.4", "short constructor", CREATION),
    ("Vault/vyper-0.2.16-legacy-gas", "vyper-0.2", "short wide answers", ANSWERS),
]


def tried(folder, build, specification, word):
    """Why the package is refused, or None."""
    folder.mkdir()
    name = build.split("/")[0]
    text = (COMPILED / "specs" / specification / f"{name}.hence").read_text()
    head = f"contract {name} {{\n"
    assert text.count(head) == 1 and "decodes" not in text
    source = folder / f"{name}.hence"
    source.write_text(text.replace(head, f"{head}  decodes {word}\n") if word else text)
    for command in (["lift", COMPILED / build, "-o", folder / "work"], ["link", folder / "work", source, "-o", folder / "package"]):
        subprocess.run([sys.executable, "-B", "-m", "backend.lift", *map(str, command)], cwd=ROOT, check=True, capture_output=True)
    try:
        core.verify(source, folder / "package", core.BLOCK, first=True)
    except core.Rejected as exc:
        return exc.reason
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    failed = 0
    with TemporaryDirectory(prefix="hence-decodes-") as root, ThreadPoolExecutor(args.jobs) as pool:
        runs = [(build, word, word == true, pool.submit(tried, Path(root) / f"{n}-{i}", build, specification, word))
                for n, (build, specification, true, words) in enumerate(BUILDS) for i, word in enumerate(words)]
        for build, word, true, run in runs:
            reason = run.result()
            ok = reason == (None if true else "condition")
            failed += not ok
            print(f"{'ok  ' if ok else 'FAIL'} {build}, {f'decodes {word}' if word else 'without a word'}: {reason or 'verified'}", flush=True)
    if failed:
        raise SystemExit(f"{failed} of {len(runs)} failed")


if __name__ == "__main__":
    main()
