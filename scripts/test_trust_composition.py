"""Exercise the trusted release checks separately with either solver."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from property_proof import WORK
from trust_composition import histories, replacements


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=("z3", "cvc5"), required=True)
    parser.add_argument("--only", choices=("histories", "replacements"))
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as folder:
        if args.only != "replacements":
            histories(Path(folder), args.solver)
        if args.only != "histories":
            replacements(Path(folder), args.solver)
