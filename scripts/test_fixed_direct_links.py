"""A local direct-entry Token is valid on its own, not yet for links or upgrades."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import fixed_views as v
import fixed_pair_certificate as pairs

ROOT = v.fixed.ROOT
TOKEN = ROOT / "examples/fixed/Token.lean"
POOL = ROOT / "examples/fixed/SharePool.lean"
DENIED = "Token: --direct-entry is not supported for links or upgrades"


def reject(*args, expected=DENIED):
    proc = subprocess.run([sys.executable, "-B", "scripts/fem.py", *args, "--trust", "native"],
                          cwd=ROOT, capture_output=True, text=True)
    if proc.returncode != 1 or expected not in proc.stderr:
        raise AssertionError((args, proc.returncode, proc.stdout, proc.stderr))
    print(*args[:1], expected, flush=True)


def check(pool, guarded, direct):
    assert pairs.direct(v._image(direct, "runtime"))
    assert not pairs.direct(v._image(guarded, "runtime"))
    # Same ABI, source, and policy. Distinguish the two verified byte images.
    assert (guarded / "assumptions.json").read_bytes() == (direct / "assumptions.json").read_bytes()
    reject("link-roles", POOL, pool, "--peer", "coinX", TOKEN, guarded,
           "--peer", "coinY", TOKEN, direct)
    reject("link-roles", TOKEN, direct, "--token", "coinX")
    for first, second in ((direct, guarded), (guarded, direct)):
        reject("upgrade", TOKEN, first, TOKEN, second, "--engine", "fixed")
    with TemporaryDirectory() as tmp:
        out = Path(tmp) / "out"
        reject("certify", TOKEN, out, "--engine", "fixed", "--direct-entry", "--token", "coinX",
               "--pair-scope", ROOT / "examples/fixed/Token.scope.json",
               expected="--direct-entry requires --pair-scope without --token")
        assert not out.exists()
        # A valid direct runtime spliced into the wrong package must fail the
        # independent byte comparison before reaching the entry policy.
        crossed = Path(tmp) / "crossed"
        shutil.copytree(guarded, crossed)
        shutil.copyfile(direct / "runtime.hex", crossed / "runtime.hex")
        reject("upgrade", TOKEN, guarded, TOKEN, crossed, "--engine", "fixed",
               expected="creation.hex differs from local compilation")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for package in ("pool", "guarded", "direct"):
        p.add_argument(package, type=Path)
    args = p.parse_args()
    check(args.pool.resolve(), args.guarded.resolve(), args.direct.resolve())
