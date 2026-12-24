"""Build both Fixed allowance examples and check their execution in private Cancun nodes.

    python3 scripts/test_fixed_allowances.py --anvil
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from allowance_fixture import ROOT, chain
import test_allowance_cache
import test_allowance_query


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anvil", action="store_true", required=True, help="run both builds and Cancun tests")
    parser.add_argument("--trust", choices=["native"], help="opt in to native_decide (default: kernel replay)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    if not shutil.which("anvil"):
        parser.error("anvil is required on PATH")
    with TemporaryDirectory() as tmp:
        for name, test in (("AllowanceCache", test_allowance_cache), ("AllowanceQuery", test_allowance_query)):
            package = Path(tmp) / name
            cmd = [sys.executable, "-B", "scripts/hence_alpha.py", "build", f"examples/fixed/{name}.lean",
                   package, "--engine", "fixed"]
            if args.trust:
                cmd.extend(["--trust", args.trust])
            subprocess.run(cmd, cwd=ROOT, check=True)
            with chain.anvil() as rpc:
                test.exercise(rpc, package)


if __name__ == "__main__":
    main()
