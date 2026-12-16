"""Check all three market sources through the CLI and replay the edited package."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify_market as market


def edits(original):
    lp, exchange, actions = market.SOURCES
    return {
        lp: (original[lp].replace(b"move(", b"reallocate(")
             .replace(b"let sender =", b"let holder =").replace(b"(sender, to,", b"(holder, to,")
             .replace(b"let spender =", b"let delegate =")
             .replace(b"amount <= limit(owner, spender)", b"amount <= limit(owner, delegate)")
             .replace(b"limit(owner, spender) -= amount", b"limit(owner, delegate) -= amount")),
        exchange: (original[exchange].replace(b"numerator", b"dividend")
                   .replace(b"denominator", b"divisor")),
        actions: original[actions].replace(b"msg.value >= 1000000000", b"msg.value >= 7000000001"),
    }


def fem(cwd, *args, reject=False):
    result = subprocess.run([sys.executable, "-B", market.ROOT / "scripts/fem.py", *args],
                            cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert result.returncode == (1 if reject else 0), (args, result.returncode, result.stdout)
    assert "Traceback (most recent call last)" not in result.stdout, result.stdout
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--explain-only", action="store_true")
    options = parser.parse_args()
    original = market.read(market.ROOT / "examples/historical", market.SOURCES)
    changed = edits(original)
    with TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        source, folder = cwd / "sources", cwd / "package"
        source.mkdir()
        for name, data in original.items():
            (source / name).write_bytes(data)
        strict = ("explain", source, "--engine", "market")
        reference = fem(cwd, *strict).split("Methods  ")[1].strip()
        # Check each file independently, so one mismatch cannot mask a missing check.
        for name, data in changed.items():
            assert data != original[name], name
            (source / name).write_bytes(data)
            fem(cwd, *strict, reject=True)
            (source / name).write_bytes(original[name])

        for name, data in changed.items():
            (source / name).write_bytes(data)
        flags = ("--engine", "market-slices")
        explanation = fem(cwd, "explain", source, *flags)
        assert "PARTIAL" in explanation and explanation.split("Methods  ")[1].strip() == reference
        for name, before, after in (("Exchange.fem", b"997", b"998"),
                                    ("LiquidityToken.fem", b"amount <= src.units", b"amount < src.units")):
            assert before in changed[name], name
            (source / name).write_bytes(changed[name].replace(before, after))
            fem(cwd, "explain", source, *flags, reject=True)
            (source / name).write_bytes(changed[name])
        print("Checked reference sources, renamed imports, edited floor and five source rejections", flush=True)
        if options.explain_only:
            return

        checked = None
        for command in ("build", "verify"):
            out = fem(cwd, command, source, folder, *flags, "--trust", "native")
            report = json.loads(out.splitlines()[-1])
            assert report["scope"] == "market-linked-slices"
            assert report["trust"]["policy"] == "native"
            assert report["coverage"]["initialPayment"] == {
                "comparison": ">=", "amount": 7000000001, "effectiveMinimum": 7000000001}
            assert market.read(folder, market.SOURCES) == changed
            assert set(report["sha256"]) == market.FILES
            assert report["sha256"] == {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                        for p in folder.iterdir()}
            assert checked is None or checked == report
            checked = report
            print(command, "market-slices with three edited sources", flush=True)


if __name__ == "__main__":
    main()
