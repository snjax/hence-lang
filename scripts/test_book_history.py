"""Measure debit frequencies by effect shape and check optional package replay."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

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
    def test_preview_imports_only_inference(self):
        source = fixed_views.fixed_source
        with patch.object(fixed_views.fixed, "_lake") as lake, \
                patch.object(fixed_views, "propose") as propose:
            fixed_views.book_preview(SOURCE.read_bytes())
        built = lake.call_args.args
        self.assertEqual(built[0], "build")
        self.assertIn(source.MODEL_MODULE, built)
        request, name = propose.call_args.args
        self.assertEqual(name, source.NAMESPACE)
        for module in (source.MODULE, "Hence.IR.Auto.Batch.PairNetwork", "Hence.IR.Auto.Batch.PairHistory"):
            self.assertNotIn(module, built)
            self.assertNotIn("import " + module, request)
        self.assertIn(source.declarations(SOURCE.read_bytes(), model_only=True), request)

    def test_deployment_price_excludes_other_objectives(self):
        with TemporaryDirectory() as folder:
            package = Path(folder) / "book"
            prefix = [sys.executable, "-B", "scripts/hence_alpha.py", "build", SOURCE, package,
                      "--trust", "native", "--expected-calls"]
            for options in (["1"], ["0", "--call-history", HISTORY], ["0", "--guarded"]):
                result = subprocess.run([*prefix, *options], cwd=ROOT, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("--expected-calls", result.stderr)
                self.assertFalse(package.exists())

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


def check_debit_barrier(code, broken):
    from test_source_book import check_lifted_barrier
    ns = fixed_views.fixed_source.NAMESPACE
    # An unused error changes the ABI catalog but not either debit.
    # Exercise the actual raw allowance path with the extra declaration,
    # and the ordinary balance path with the source that produced the image.
    # Replace DUP2 with DUP1 before LT. Now both operands of LT are
    # identical and the transfer silently wraps on credit overflow.
    credit = bytes.fromhex("80548201828110")
    if code.count(credit) != 1:
        raise AssertionError("expected a shared carry check using the live amount")
    wrapped = code.replace(credit, bytes.fromhex("80548201828010"))
    original = SOURCE.read_bytes()
    extra = original.replace(b"  constructor(", b"  error Ack(address)\n  constructor(")
    assert extra != original
    for name, raw in (("transfer", original), ("transferFrom", extra)):
        source = fixed_views.fixed_source.declarations(raw)
        full = fixed_views.propose(fixed_views._prelude(ns, source), ns)
        preview = fixed_views.book_preview(raw)
        assert preview[:2] == full[:2] and preview[2].rows == full[2].rows and preview[3:] == full[3:]
        plan, getters, updates, methods, *_ = full
        out = fixed_views.fixed_update_image.compile_runtime(
            updates, getters=getters, methods=methods, order=list(methods), guarded=False,
            creation_plan=plan, match_code=code)
        idx = list(methods).index(name)
        start = out.body_pc[idx]
        valid = fixed_views.lift.guarded_reason(code, start, delayed=True)
        invalid = fixed_views.lift.guarded_reason(broken, start, delayed=True)
        unchecked = fixed_views.lift.guarded_reason(wrapped, start, delayed=True)
        check_lifted_barrier(source, idx, valid, invalid, unchecked, table="pairBase" in updates.rows[name])
    print("Lean rejected a lost static exception and a missing credit carry check.", flush=True)


def integration():
    from test_source_book import check_chain
    with TemporaryDirectory() as folder:
        package = Path(folder) / "token"
        hint = Path(folder) / "requests.json"
        hint.write_bytes(HISTORY.read_bytes())
        cmd = [sys.executable, "-B", "scripts/hence_alpha.py"]
        args = [SOURCE, package, "--trust", "native"]
        subprocess.run([*cmd, "build", *args, "--call-history", hint], cwd=ROOT, check=True)
        hint.unlink()
        subprocess.run([*cmd, "verify", *args], cwd=ROOT, check=True)
        check_chain(package)
        image = package / "runtime.hex"
        code = bytes.fromhex(image.read_text())
        # Every earlier validation must still use the ordinary reject
        # block. Only the shared debit refusal carries a static barrier.
        failure = bytes.fromhex("5b5f5f5d5f5ffd")
        if code.count(failure) != 1 or code.count(bytes.fromhex("5f5f5d")) != 1:
            raise AssertionError("expected exactly one shared debit refusal probe")
        # POP in place of TSTORE preserves the empty result of a regular
        # denial, but STATICCALL would now return unused gas.
        broken = code.replace(failure, bytes.fromhex("5b5f5f505f5ffd"))
        check_debit_barrier(code, broken)
        image.write_text(broken.hex() + "\n")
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
