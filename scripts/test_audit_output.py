"""A long theorem name can force Lean to wrap the axiom list."""
import unittest

from check import check_axioms


class Reports(unittest.TestCase):
    name = "IR.Auto.FrameProof.Remote.Sequence.Handles.rollback"
    header = f"'FormalEVM.{name}' "
    wrapped = header + "depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"

    def test_permitted(self):
        check_axioms(self.wrapped, [self.name])
        check_axioms(self.header + "does not depend on any axioms\n", [self.name])

    def test_invalid(self):
        for text in ("", self.wrapped * 2, self.wrapped.replace("Quot.sound", "sorryAx"),
                     self.wrapped.replace("propext,", "propext, extra,"), self.wrapped[:-2]):
            with self.subTest(text=text), self.assertRaises(SystemExit):
                check_axioms(text, [self.name])


if __name__ == "__main__":
    unittest.main()
