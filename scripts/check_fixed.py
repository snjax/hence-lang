"""Run a read-only Fixed regression against freshly built imports."""
from pathlib import Path
import runpy
import sys

import check

sys.path.insert(0, str(check.ROOT))
from scripts import lake_build


def main():
    name, = sys.argv[1:]
    if name not in check.FIXED_TESTS + check.FIXED_TYPED_TESTS or not __debug__:
        raise ValueError("Expected a Fixed control with assertions enabled")
    path = Path(__file__).with_name(f"test_fixed_{name}.py")
    sys.argv = [str(path)]
    if name == "send_errors":
        sys.argv.append("--liquidity")
    elif name in check.FIXED_TESTS and name != "liquidity":
        sys.argv.append("--linked")
    with lake_build.prebuilt_imports():
        runpy.run_path(str(path), run_name="__main__")


if __name__ == "__main__":
    main()
