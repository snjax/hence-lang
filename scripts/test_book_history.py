"""Measure debit frequencies by effect shape and check optional package replay."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import fixed_views

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/fixed/Token.hence"
HISTORY = ROOT / "bench/results/token_compilers/strict/requests.json"


def indexed(*, pair=False, delegated=False):
    first, i = (["arg", 0], 1) if delegated else (["caller", 0], 0)
    return {"pairBase" if pair else "senderBase": 1, "log_offset": 64 if pair else 0,
            "tests": [["subFinite"]] if delegated else [], "logs": [{"args": [
                [True, first], [True, ["arg", i]], [False, ["arg", i+1]]]}]}


class History(unittest.TestCase):
    def test_abi_offsets(self):
        rows = {"send": indexed(), "spend": indexed(pair=True, delegated=True),
                "grant": indexed(pair=True), "guarded": dict(indexed(), errors=["error"])}
        methods = {name: (i, 3 if name == "spend" else 2, False)
                   for i, name in enumerate(rows, 1)}

        def call(tag, *args):
            return tag.to_bytes(4, "big") + b"".join(x.to_bytes(32, "big") for x in args)

        ignored = [(0, 0, data) for data in (
            b"", call(1, 0, 0)[:-1], call(2, 0, 0), call(1, 2**160, 0), call(2, 1, 2**160, 0),
            call(3, 1, 0), call(4, 1, 0), call(5, 1, 0), call(0xa9059cbb, 1, 0))]
        ignored.append((0, 1, call(1, 1, 0)))
        charge = fixed_views.fixed_updates.zero_move_percent
        self.assertEqual(charge(rows, methods, ignored), 0)
        valid = [(0, 0, call(1, 0, 7)), (0, 0, call(2, 1, 0, 2)),
                 (0, 0, call(2, 1, 2, 0) + b"suffix")]
        self.assertEqual(charge(rows, methods, ignored + valid), 33)
        self.assertEqual(charge(rows, methods, valid + [(0, 0, call(1, 1, 0))]), 50)


def integration():
    from test_source_book import check_chain
    with TemporaryDirectory() as folder:
        package = Path(folder) / "token"
        hint = Path(folder) / "requests.json"
        hint.write_bytes(HISTORY.read_bytes())
        cmd = [sys.executable, "-B", "scripts/hence.py"]
        args = [SOURCE, package, "--trust", "native"]
        subprocess.run([*cmd, "build", *args, "--call-history", hint], cwd=ROOT, check=True)
        hint.unlink()
        subprocess.run([*cmd, "verify", *args], cwd=ROOT, check=True)
        check_chain(package)
        image = package / "runtime.hex"
        image.write_text(image.read_text()[:-3] + "fe\n")
        bad = subprocess.run([*cmd, "verify", *args], cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if not bad.returncode or "differs" not in bad.stdout:
            raise AssertionError(bad.stdout)
        print("Rejected altered runtime after deleting the forecast.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linked", action="store_true")
    args = parser.parse_args()
    if not unittest.main(argv=[sys.argv[0]], exit=False).result.wasSuccessful():
        sys.exit(1)
    if args.linked:
        integration()
