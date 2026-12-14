"""Run with z3-solver and cvc5 installed. No solver is imported by verify_auto."""
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest.mock import patch

from test_auto import ROOT, WORK, parse, sample, trial

sys.path.insert(0, str(ROOT))
from backend.auto import compile_ast


def main():
    reserve = sample("Reserve")
    product = sample("Product")
    # This proof needs linear arithmetic across expressions, beyond the
    # optimizer's cheap matching rule. The denominator still dominates n*997.
    edit = product.replace(b"x * 1000 + weighted", b"x * 1000 + amount * 998")
    for raw in (reserve, product, edit):
        parsed = parse(raw)
        default = compile_ast(parsed)
        images = [compile_ast(parsed, smt=solver) for solver in ("z3", "cvc5")]
        assert images[0] == images[1]
        if raw == edit:
            assert len(images[0].runtime) < len(default.runtime)
        else:
            assert images[0] == default
        print(parsed["ast"]["contract"]["name"], len(default.runtime),
              len(images[0].runtime), flush=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        # Force the optimizer to trust a false answer. The submitted image
        # has consistent CREATE, router, ABI and instructions, but lacks the
        # implicit debit guard. Only the arithmetic proof should reject it.
        with patch("backend.auto_guards.implies", return_value=True):
            trial(base / "liar", "Unsound solver", reserve, smt="z3", reject=True)
        trial(base / "changed", "Edited denominator", edit, smt="cvc5")


if __name__ == "__main__":
    main()
