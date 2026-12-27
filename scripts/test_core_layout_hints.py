"""Exercise storage hint translation without building a certificate."""
from unittest import TestCase, main
from unittest.mock import patch

import core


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
