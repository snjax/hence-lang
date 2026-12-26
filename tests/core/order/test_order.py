#!/usr/bin/env python3
"""Whether a proof is found must not depend on the numbers in the names of variables.

Every command before a certificate shifts these numbers. A search that traverses a hash table of terms then sees
them in another order, and may run out of effort. The same goals and contracts are proved here behind 0, 1, 2, 5
and 17 commands more. The outcome has to be the same, and the work nearly so."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import core

SHIFTS = 0, 1, 2, 5, 17
# How far the heartbeats of two shifts, in thousands, may be apart. Lean's own tables still differ a little.
SPREAD, SMALL = 0.005, 3
# A contract, with the paths to prove or none for all of them.
CONTRACTS = ("examples/auto/Grant.hence", ""), ("tests/core/theorems/OneVirtualUnit.hence", "3.4 ")
# The most work for a path, in the same unit. One rule more once made nine times of it, and every proof was still found.
MOST = {"3.4/7 withdraw(uint256), revert at pc 161": 60000}
# These tables have no order of their own. NameSet and NameMap are only asked for members.
TABLES = re.compile(r"Std\.(Ext)?(D?Hash|D?Tree)(Map|Set)|\bFVarId(Map|Set)\b|\bMVarId(Map|Set)\b|\bPersistentExpr|\bPHash|\bPersistentHash|\bRBMap|\bLean\.Expr(Map|Set)\b")


class Certificate(Exception):
    """Carries the text of a certificate out of the driver."""


def certificate(source, folder):
    def stop(*args, questions=0, **options):
        # the limit of hard questions is no part of the certificate
        raise Certificate(core.certificate(*args, **options))
    old, core.check = core.check, stop
    try:
        core.build(ROOT / source, folder / "package", core.BLOCK)
    except Certificate as c:
        return str(c)
    finally:
        core.check = old
    raise AssertionError(f"{source} came to no certificate")


def shifted(text, n):
    head, gap, tail = text.partition("\n\n")
    return head + gap + "set_option maxRecDepth 10000\n" * n + tail


def goals(text, folder, n):
    file = folder / f"Goals{n}.lean"
    file.write_text(shifted(text, n))
    out, err, _ = core.lean("--json", file)
    said = [json.loads(x)["data"].split() for x in out.splitlines()]
    found = {x[1]: (x[2], int(x[3])) for x in said if x[:1] == ["order"]}
    assert found, out + err
    return found


def paths(text, folder, n, only):
    file, log = folder / f"Certificate{n}.lean", folder / f"progress{n}"
    file.write_text(shifted(text, n))
    # Given in the file, these options would be commands themselves.
    out, err, _ = core.lean(f"-Dweak.hence.core.progress={log}", *([f"-Dweak.hence.core.only={only}"] if only else []), "--json", file)
    found, name = {}, ""
    # Paths that are proved at the same time mix their lines, but each result follows its own name.
    for line in log.read_text().splitlines() if log.exists() else []:
        if m := re.fullmatch(r"  (proved|open) after \d+ ms, (\d+) beats", line):
            found[name] = m[1], int(m[2])
        elif not line.startswith(" "):
            name = line
    assert found, out + err
    return found


class Order(unittest.TestCase):
    maxDiff = None

    def same(self, runs):
        first = runs[0]
        for n, run in zip(SHIFTS, runs):
            with self.subTest(commands=n):
                self.assertEqual({k: v[0] for k, v in run.items()}, {k: v[0] for k, v in first.items()})
        for name in first:
            beats = [run[name][1] for run in runs if name in run]
            with self.subTest(name=name):
                self.assertLessEqual(max(beats), (1 + SPREAD) * min(beats) + SMALL, dict(zip(SHIFTS, beats)))
                self.assertLessEqual(max(beats), MOST.get(name, max(beats)), "too much work for this path")

    def test_goals_and_contracts(self):
        core.tactics("compiled")
        with TemporaryDirectory() as tmp, ThreadPoolExecutor(2) as pool:
            jobs = {}
            text = (ROOT / "tests/core/order/Goals.lean").read_text()
            jobs["goals"] = [pool.submit(goals, text, Path(tmp), n) for n in SHIFTS]
            for source, only in CONTRACTS:
                folder = Path(tmp) / Path(source).stem
                folder.mkdir()
                text = certificate(source, folder)
                jobs[source] = [pool.submit(paths, text, folder, n, only) for n in SHIFTS]
            for name, runs in jobs.items():
                with self.subTest(source=name):
                    runs = [r.result() for r in runs]
                    print(name, *(f"\n  {k}: {[r.get(k) for r in runs]}" for k in runs[0]), flush=True)
                    self.same(runs)
                    if name == "tests/core/theorems/OneVirtualUnit.hence":
                        self.assertLessEqual(set(MOST), set(runs[0]), "a path with a limit has another name now")
                    if name != "goals":
                        self.assertEqual({v[0] for v in runs[0].values()}, {"proved"})
                    else:
                        self.assertEqual([k for k, v in runs[0].items() if v[0] == "open"], ["false"])

    def test_no_table_without_order(self):
        found = []
        for folder in ("Tactic", "Exec"):
            for path in (ROOT / "Hence/Core" / folder).glob("**/*.lean"):
                if path.name != "Ordered.lean":
                    found += [f"{path.relative_to(ROOT)}:{i}: {line.strip()}" for i, line in enumerate(path.read_text().splitlines(), 1)
                              if TABLES.search(line) or folder == "Exec" and re.search(r"(?<!Tactic\.)\bExpr(Map|Set)\b", line)]
        self.assertEqual(found, [], "Hence/Core/Tactic/Ordered.lean has tables that keep the order of arrival")


if __name__ == "__main__":
    unittest.main()
