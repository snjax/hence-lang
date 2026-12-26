"""Unchanged code that looks for the code of a contract before it calls it, and gives up if nobody is there.

    python3 -B scripts/test_core_gone.py [--jobs N]

solc up to 0.8.9 and every Vyper ask for this before each call, and the call of the specification has to fail then for the
reason that the source states. The pool from tests/compiled asks its token twice in `buy` and has written nothing before the
second call, which lets others in. So the state at this call is the one at entry, without a change.

Stake (tests/core/gone) packs the fields of each stake into one slot and the count of stakes beside the owner, and asks its token
after it wrote them. The excuse of an address without code has to hold there as well, with all of its methods.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
COMPILED = ROOT / "tests/compiled"
METHOD = "buy(uint256)"
GONE = ROOT / "tests/core/gone"
SAID = ("(price, buy, token) else its reason", '(price, buy, token) else "gone"')
CASES = {       # the build, the folder of the specification, changes of the text, and why it is refused
    "a state without changes": ("solc-0.8.4-legacy-200", "solidity-0.8", (), None),
    "the same in Vyper": ("vyper-0.4.3-legacy-gas", "vyper-0.4", (("contract Pool {", "contract Pool {\n  decodes short constructor"),), None),
    "the source states another reason": ("solc-0.8.4-legacy-200", "solidity-0.8", (SAID,), "condition"),
    # The whole contract: packed fields that are written before the call, and the excuse at the call.
    "packed fields before the call": ("solc-0.8.4-legacy-200", "Stake", (), None),
}


def refused(folder, build, specification, changes):
    """Why the method is refused, or None. The specification "Stake" is the whole of that contract."""
    folder.mkdir()
    whole = specification == "Stake"
    name, compiled = ("Stake", GONE) if whole else ("Pool", COMPILED)
    text = (GONE / "specs/Stake.hence" if whole else COMPILED / "specs" / specification / "Pool.hence").read_text()
    for old, new in changes:
        assert text.count(old) == 1, f"{old} is not in the source once"
        text = text.replace(old, new)
    source, package = folder / f"{name}.hence", folder / "package"
    source.write_text(text)
    for command in (["lift", compiled / name / build, "-o", folder / "work"], ["link", folder / "work", source, "-o", package]):
        subprocess.run([sys.executable, "-B", "-m", "backend.lift", *map(str, command)], cwd=ROOT, check=True, capture_output=True)
    run = subprocess.run([sys.executable, "-B", ROOT / "scripts/core.py", "verify", source, package, *([] if whole else ["--only", METHOD]),
                          "--json"], cwd=ROOT, text=True, capture_output=True)
    if run.returncode == (0 if whole else 4):     # the contract holds, or this method holds and the others were left out
        return None
    if run.returncode != 3:
        raise RuntimeError(run.stderr or run.stdout)
    return json.loads(run.stdout.splitlines()[-1])["reason"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    wrong = 0
    with TemporaryDirectory(prefix="hence-gone-") as root, ThreadPoolExecutor(args.jobs) as pool:
        runs = [(name, case[-1], pool.submit(refused, Path(root) / str(n), *case[:-1])) for n, (name, case) in enumerate(CASES.items())]
        for name, wanted, run in runs:
            reason = run.result()
            wrong += reason != wanted
            print(f"{'ok   ' if reason == wanted else 'WRONG'} {name}: {reason or 'proved'}", flush=True)
    return wrong > 0


if __name__ == "__main__":
    sys.exit(main())
