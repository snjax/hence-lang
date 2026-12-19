"""Change constructor semantics and bytecode independently of runtime methods."""
from pathlib import Path
from tempfile import TemporaryDirectory

import auto_parameter
from test_auto import WORK, parse, trial, sample


def change(index, original, replacement):
    def mutate(init):
        assert init[index] == original
        return init[:index] + bytes([replacement]) + init[index+1:]
    return mutate


def exercise(base):
    amount = sample("Initial")
    admin = sample("Guardian")
    trial(base/"amount", "All uint256 arguments", amount)
    trial(base/"admin", "External admin and typed notice", admin)
    trial(base/"limited", "Unproved input bound", amount.replace(
        b"constructor", b"invariant held <= 10000\n  constructor"), reject=True)
    for label, mutation in (
            ("length", change(3, 0x38, 0x36)),
            ("address width", change(24, 160, 161)),
            ("slot", change(30, 0, 1))):
        trial(base/label.replace(" ", "_"), "Incorrect constructor " + label, admin,
              reject=True, reason="false", creation_fault=mutation)
    for change_ in (amount.replace(b"= amount", b"= 123"),
                    amount.replace(b"amount: UInt", b"amount: UInt, second: UInt")):
        try:
            data = parse(change_)
            assert auto_parameter.batch(data)
            auto_parameter.assignment(data)
        except ValueError as err:
            assert "constructor" in str(err)
        else:
            raise AssertionError("expected the multi-binding path instead")


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        exercise(Path(tmp))
