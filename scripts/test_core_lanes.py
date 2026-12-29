"""Check an exported placement certificate and the reservation of an existing layout."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main

import core_lanes


class Placement(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.package = Path(tmp.name)
        self.source = Path("examples/core/ThreePool.hence")
        self.names = ["reserve", "accrued"]

    def test_verified_access(self):
        source = self.package / "Scale.hence"
        source.write_text("""contract Scale {
  enum Coin { a, b, c }
  const unit[Coin] = [1, 10^12, 10^12]
  state balance: UInt[Coin]
  invariant each k in Coin { balance[k] * unit[k] <= 10^30 }
  external set(k: Coin, n: UInt) {
    require n * unit[k] <= 10^30
    balance[k] = n
  }
  external read(k: Coin) { return balance[k] }
}
""")
        target = self.package / "build"
        def check(verb, status):
            p = subprocess.run([sys.executable, "-B", "scripts/core.py", verb, source, target,
                                "--jobs", "2", "--first", "--json"], text=True, capture_output=True)
            self.assertEqual(p.returncode, status, (p.stderr + p.stdout)[:800])
            return json.loads(p.stdout)

        self.assertEqual(check("build", 0)["theorem"], "Certificate.verified")
        file = target / "hints.json"
        good = json.loads(file.read_text())
        a, b, c = ("balance.@" + str(i) for i in range(3))
        places = good["places"]
        self.assertEqual([places[k]["width"] for k in (a, b, c)], [128, 64, 64])
        self.assertEqual(len({(v["entry"], v["field"]) for v in places.values()}), 1)
        for label, changes in (
            ("too narrow", {a: places[a] | {"width": 99}}),
            ("overlap", {c: places[b]}),
            ("duplicate", {"balance.@01": places[b]}),
            ("out of range", {"balance.@3": places[c]}),
            ("missing", {}),
            ("swapped", {b: places[c], c: places[b]}),
        ):
            with self.subTest(label=label):
                proposed = places | changes
                if label == "missing":
                    del proposed[b]
                file.write_text(json.dumps(good | {"places": proposed}))
                report = check("verify", 3)
                self.assertEqual(report["status"], "rejected")
                if label != "swapped":
                    self.assertEqual(report["reason"], "layout")

    def test_certificate(self):
        certificate = self.package / "Proposal.lean"
        lanes = core_lanes.run(self.source, self.names, certificate=certificate)
        self.assertEqual({x["slot"] for x in lanes}, {0, 1})
        code = certificate.read_text()
        self.assertNotIn("Lanes.propose", code)
        bad = code.replace('⟨"reserve", [0], 0, 0, 128⟩', '⟨"reserve", [0], 0, 0, 99⟩')
        self.assertNotEqual(code, bad)
        with self.assertRaisesRegex(ValueError, "native_decide"):
            core_lanes.verify(bad)

    def test_reserved(self):
        # The first path owns slots 0 through 255, including all unused keys.
        source = Path("tests/core/Board.hence")
        (self.package / "source.hence").write_text(source.read_text())
        path = {"root": 0, "steps": [{"row": 1, "size": 256}], "fields": 1}
        hints = {"layout": {"entries": [path], "tagBytes": 32, "fieldBits": 0},
                 "places": {"price": {"entry": 0, "field": 0, "shift": 0}}}
        file = self.package / "hints.json"
        file.write_text(json.dumps(hints))
        tables = ["posted", "halted"]
        with self.assertRaisesRegex(ValueError, "native_decide"):
            core_lanes.run(source, tables, 255, self.package)
        lanes = core_lanes.run(source, tables, 256, self.package)
        self.assertEqual({x["slot"] for x in lanes}, {256})
        with self.assertRaisesRegex(ValueError, "differs"):
            core_lanes.existing("another source", self.package)
        path["fields"] = 2
        file.write_text(json.dumps(hints))
        with self.assertRaisesRegex(ValueError, "unused fields"):
            core_lanes.existing(source.read_text(), self.package)


if __name__ == "__main__":
    main()
