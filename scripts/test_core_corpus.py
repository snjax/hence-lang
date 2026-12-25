#!/usr/bin/env python3
"""The count of core_corpus.py notices a proof that is lost.

    python3 -B scripts/test_core_corpus.py

One source gets bytecode that divides by another number. The run has to fail and name this source and no other.
"""
import contextlib
import io
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import core_corpus as corpus

SUM, DOUBLE = "tests/formula/SumOverThree.hence", "tests/formula/Double.hence"


def run(stored, *args, **replaced):
    """Exit code, output and stored list of a run that compares with STORED."""
    with TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as said:
        store = Path(tmp, "corpus.json")
        store.write_text(json.dumps(stored))
        with patch.multiple(corpus, STORE=store, **replaced):
            code = corpus.main([str(x) for x in args])
        return int(code or 0), said.getvalue(), json.loads(store.read_text())


def answers(rows):
    """Instead of the engine: the next of ROWS for each attempt at a source, and who was tried with how many threads."""
    tried = []

    def attempt(path, out, seconds, whole, threads=2):
        tried.append((corpus.name(path), threads))
        return rows[corpus.name(path)].pop(0), "as told"
    return attempt, tried


class Corpus(unittest.TestCase):
    def test_a_source_that_is_made_to_fail(self):
        lower = corpus.stock.lower

        def altered(spec):
            if spec["name"] == "SumOverThree":
                (value,), = [row["values"] for row in spec["methods"][0]["body"]]
                self.assertEqual((value[0], value[2]), ("div", 3))
                value[2] = 4
            return lower(spec)
        stored, sources = {SUM: "proved", DOUBLE: "proved"}, [corpus.ROOT/SUM, corpus.ROOT/DOUBLE]
        code, said, _ = run(stored, *sources)
        self.assertEqual((code, said.count("LOST")), (0, 0), said)
        with patch.object(corpus.stock, "lower", altered):
            code, said, _ = run(stored, *sources)
        self.assertEqual(code, 1, said)
        self.assertEqual([x for x in said.splitlines() if x.startswith("LOST")], [f"LOST: {SUM} was proved and is open now"])
        self.assertEqual(json.loads(said.splitlines()[-1])["lost"], 1)

    def test_sources_of_one_name_have_files_of_their_own(self):
        with TemporaryDirectory() as tmp:
            pair = [corpus.ROOT/x for x in ("examples/cells/Pair.hence", "examples/auto/formulas/Pair.hence")]
            code, said, _ = run({corpus.name(x): "proved" for x in pair}, "--out", tmp, *pair)
            self.assertEqual(code, 0, said)
            files = sorted(Path(tmp).glob("*.lean"))
            self.assertEqual(len(files), 2)
            self.assertNotEqual(*(x.read_text() for x in files))

    def test_a_proof_out_of_time_gets_a_second_try_alone(self):
        for second, code in ("proved", 0), ("timeout", 1), ("open", 1):
            attempt, tried = answers({SUM: ["timeout", second], DOUBLE: ["proved"]})
            with patch.dict(corpus.os.environ, LEAN_NUM_THREADS="7"):
                got, said, _ = run({SUM: "proved", DOUBLE: "proved"}, corpus.ROOT/SUM, corpus.ROOT/DOUBLE, attempt=attempt)
            self.assertEqual((got, tried[-1]), (code, (SUM, 7)), said)
            self.assertEqual(said.count("LOST"), code)
        # What is stored as out of time needs no second try.
        attempt, tried = answers({SUM: ["timeout"]})
        self.assertEqual(run({SUM: "timeout"}, corpus.ROOT/SUM, attempt=attempt)[0], 0)
        self.assertEqual(len(tried), 1)

    def test_every_step_back_is_a_loss_and_a_step_forward_is_none(self):
        far = corpus.FAR
        for old in far:
            for new in far:
                attempt, _ = answers({SUM: [new, new]})
                code, said, stored = run({SUM: old}, corpus.ROOT/SUM, attempt=attempt)
                self.assertEqual(code, far[new] < far[old], (old, new))
                self.assertEqual("better, store it" in said, far[new] > far[old], (old, new))
                self.assertEqual(stored, {SUM: old})

    def test_the_whole_list(self):
        """Without a source on the command line each of them needs a result, and each result a source."""
        names = [corpus.name(p) for p in corpus.CORPUS]
        everything = dict.fromkeys(names, "proved")
        for stored, found in ((everything, []), ({x: "proved" for x in names if x != SUM}, [f"LOST: {SUM} has no stored result"]),
                              (everything | {"tests/formula/Gone.hence": "proved"}, ["LOST: tests/formula/Gone.hence has a stored result and no source"])):
            attempt, _ = answers({x: ["proved"] for x in names})
            code, said, _ = run(stored, attempt=attempt)
            self.assertEqual([x for x in said.splitlines() if x.startswith("LOST")], found)
            self.assertEqual(code, bool(found))

    def test_the_stored_list(self):
        stored = json.loads(corpus.STORE.read_text())
        self.assertEqual(list(stored), [corpus.name(p) for p in corpus.CORPUS])
        self.assertLessEqual(set(stored.values()), set(corpus.FAR))
        # The list says what is not proved, and that is little.
        self.assertGreater(list(stored.values()).count("proved"), 100)

    def test_write(self):
        attempt, _ = answers({SUM: ["open"]})
        code, _, stored = run({SUM: "proved", DOUBLE: "proved"}, "--write", corpus.ROOT/SUM, attempt=attempt)
        self.assertEqual((code, stored), (0, {DOUBLE: "proved", SUM: "open"}))


if __name__ == "__main__":
    unittest.main()
