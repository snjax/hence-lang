"""Exercise storage hint translation without building a certificate."""
from dataclasses import replace
from unittest import TestCase, main
from unittest.mock import patch

import core
from backend.core import hints, ir, layout, upgrade


class Hints(TestCase):
    def setUp(self):
        self.path = {"root": {"erc7201": "example"}, "steps": [{"map": "key-slot"}], "fields": 2}
        self.layout = {"entries": [self.path]}
        self.places = {"x": {"entry": 0, "field": 0}, "y": {"entry": 0, "field": 1}}

    def test_source_indices(self):
        for entry, field in [(1, 0), (0, 2)]:
            with self.subTest(entry=entry, field=field), self.assertRaisesRegex(ValueError, "z"):
                core.ways(self.layout, self.places | {"z": {"entry": entry, "field": field}})

    def test_single_operation(self):
        for step in [{"map": [], "field": 0}, {"map": "key-slot", "row": 1, "size": 2}, {"map": {}}, {}]:
            self.path["steps"] = [step]
            with self.subTest(step=step), self.assertRaises(ValueError):
                core.ways(self.layout, self.places)

    def test_rectangles(self):
        families = [ir.Family("state"), ir.Family("matrix", ("uint8", "uint16"), (("bid", 256), ("ask", 256))),
                    ir.Family("quota", ("address", "address"))]
        places = layout.allocate(families)
        p = places["matrix"]
        self.assertEqual((p.kind, p.base, p.stride), ("row", 1, 1 << 24))
        self.assertEqual(p.slot((1, 0), "bid"), 1 + (1 << 16))
        last = p.slot((255, 65535), "ask")
        self.assertEqual(last, 2 << 24)
        self.assertEqual(places["quota"].kind, "hashed")
        source, index = hints.entries(places, False)
        entries, moved, _, _ = core.ways(source, index)
        self.assertEqual(len(entries), 4)
        self.assertEqual([moved[k]["entry"] for k in ("quota", "matrix.bid", "matrix.ask")], [1, 2, 3])
        desc = {"families": [f.json() for f in places.values()]}
        defs = {f.name: f for f in families}
        restored = upgrade.places_of(defs, desc)
        self.assertEqual(restored, places)
        self.assertEqual(next(upgrade.vacant(restored.values())), last + 1)
        defs["matrix"] = replace(defs["matrix"], keys=("uint16", "uint8"))
        with self.assertRaises(ir.IRError):
            upgrade.places_of(defs, desc)
        for bad in [replace(p, stride=p.stride - 1), replace(p, base=-1), replace(p, base=0),
                    replace(p, base=layout.FORCED - p.stride),
                    replace(p, fields=(p.fields[0], replace(p.fields[1], offset=0)))]:
            with self.subTest(bad=bad), self.assertRaises(ir.IRError):
                layout.check([places["state"], bad])

    def test_no_rectangle(self):
        for keys in [("address", "bool"), ("uint8",)*5, ("bytes8", "uint8")]:
            with self.subTest(keys=keys):
                self.assertEqual(layout.allocate([ir.Family("x", keys)])["x"].kind, "hashed")

    def test_named_paths(self):
        self.layout["entries"].append({"scalar": [self.path["root"] | {"plus": "08"}]})
        self.places.update(z={"entry": 1, "field": 0}, alias=self.places["x"] | {"shift": 8})
        with patch.object(core, "keccak", wraps=core.keccak) as digest:
            entries, moved, reverse, names = core.ways(self.layout, self.places)
        self.assertEqual(digest.call_count, 2)
        self.assertEqual(len(names), 1)
        self.assertFalse(reverse)
        self.assertEqual(len(entries), 3)
        self.assertEqual([p["entry"] for p in moved.values()], [1, 2, 0, 1])
        self.assertEqual(moved["alias"]["shift"], 8)
        self.assertEqual(core.number("08"), core.number("0x08"))


if __name__ == "__main__":
    main()
