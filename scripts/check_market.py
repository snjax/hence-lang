"""Run one Market regression against the frozen modules owned by check.py."""
import os
from pathlib import Path
import runpy
import sys

import lake_build


def main():
    name, = sys.argv[1:]
    if not name.isidentifier():
        raise ValueError(name)
    path = Path(__file__).with_name(f"test_market_{name}.py")
    sys.argv = [str(path)]
    if name in {"surface", "segments"}:
        sys.argv.append("--linked")
    if name in {"lp_limits", "trade", "word_bounds", "floor", "input_limit"} and os.environ.get("FIXED_ANVIL") == "1":
        sys.argv.append("--anvil")
    with lake_build.prebuilt_imports():
        runpy.run_path(str(path), run_name="__main__")


if __name__ == "__main__":
    main()
