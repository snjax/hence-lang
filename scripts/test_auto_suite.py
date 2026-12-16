"""Run a single Auto regression inside check.py's frozen build."""
from pathlib import Path
import runpy
import sys

import check
import lake_build


def main():
    name, *args = sys.argv[1:]
    if name not in {case[0] for case in check.AUTO_TESTS}:
        raise ValueError(name)
    path = Path(__file__).with_name(f"test_{name}.py")
    sys.argv = [str(path), *args]
    with lake_build.prebuilt_imports():
        runpy.run_path(str(path), run_name="__main__")


if __name__ == "__main__":
    main()
