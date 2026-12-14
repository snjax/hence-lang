"""Domain checks from partial arithmetic and their order relative to effects and errors."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, sample, trial


def wrong_argument(image):
    # Load the numerator in both places. Still a valid jump table, ABI and CREATE.
    load = bytes.fromhex("602435")
    assert image.runtime.count(load) == 1
    image.runtime = image.runtime.replace(load, bytes.fromhex("600435"))


CASES = {
    "division": "external view quote(n: Nat, d: Nat) = n / d",
    "debit": "external edit(n: Nat) { x = x - n }",
    "partial": "external trim(n: Nat, d: Nat) { let a = n / d require a <= n x = a }",
    "discard": "external keep(n: Nat, d: Nat) { let a = n - d x = n }",
    "nested": "external split(a: Nat, b: Nat) { x = x / (a - b) }",
    "priority": """error Late() error Empty(Nat)
    external edit(n: Nat, d: Nat) {
      let a = n / d
      require d != 0 else Late()
      require 0 < a else Empty(n)
      x = a
    }""",
    "before": """error Zero()
    external edit(n: Nat, d: Nat) {
      require d != 0 else Zero()
      x = n / d
    }""",
}


def model(name):
    return ("contract Domain { state x: Nat " + CASES[name] + " }").encode()


def main():
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        base = Path(tmp)
        trial(base / "payout", "Payout", sample("Payout"))
        for name in CASES:
            trial(base / name, name, model(name))
        trial(base / "invalid", "Wrong divisor", model("division"),
              fault=wrong_argument, reject=True)


if __name__ == "__main__":
    main()
