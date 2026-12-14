"""A scheduled write can precede LOG, but event reads still use the entry state."""
from pathlib import Path
from tempfile import TemporaryDirectory

from test_auto import WORK, trial


VOLUME = b"""
contract Volume {
  state total: Nat
  invariant total <= 10000
  event Changed(Nat, indexed address, Nat)
  external add(amount: Nat) {
    require amount <= 10000 - total
    let after = total + amount
    total = after
    emit Changed(total, msg.sender, after)
    return after
  }
}
"""

INDEPENDENT = b"""
contract PriceChange {
  state current, fee: Nat
  event Fee(Nat)
  external update(price: Nat) {
    require price <= 10000
    current = price
    emit Fee(fee)
  }
}
"""

TYPED = VOLUME.replace(b"external add(", b"error Full(Nat)\n  external add(").replace(
    b"10000 - total", b"10000 - total else Full(total)")


def wrong_error_argument(image):
    # The A* plan shares [amount,total] across the branch. DUP2 feeds
    # the stored total into Full. DUP1 instead reports the requested amount.
    assert image.runtime.count(bytes.fromhex("5b8163")) == 1
    image.runtime = image.runtime.replace(bytes.fromhex("5b8163"), bytes.fromhex("5b8063"))


def new_for_old(image):
    # Before CALLER, SWAP3 moves the entry value over three copies of
    # the sum. DUP1 keeps all three uses of the sum (write, second event
    # word, return), but also emits it instead of the first word.
    old = bytes.fromhex("80809233925f5559525952")
    new = bytes.fromhex("80808033925f5559525952")
    assert image.runtime.count(old) == 1
    image.runtime = image.runtime.replace(old, new)


if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        image = trial(folder / "entry", "Entry and final amounts", VOLUME)
        body = image.runtime[image.starts[0]:]
        assert body.count(bytes.fromhex("600435")) == 1
        changed = trial(folder / "mutated", "Only the old event field was changed", VOLUME,
                        reject=True, reason="unsolved goals", fault=new_for_old)

        # The same mutated runtime (and creation code) is provable against
        # the contract that *explicitly* requests the new value twice.
        revised = VOLUME.replace(b"emit Changed(total,", b"emit Changed(after,")
        def keep_bytes(current):
            assert current.entries == changed.entries and current.starts == changed.starts
            assert current.slots == changed.slots
            current.runtime = changed.runtime
        other = trial(folder / "revision", "Same bytes under revised event semantics",
                      revised, fault=keep_bytes)
        assert other.reject == changed.reject
        image = trial(folder / "fee", "Read an independent event field after SSTORE", INDEPENDENT)
        assert bytes.fromhex("5f55600154") in image.runtime
        image = trial(folder / "typed", "Share the live stack with a typed error", TYPED)
        assert image.runtime.count(bytes.fromhex("600435")) == 1
        trial(folder / "wrong-payload", "Wrong live word on rejection", TYPED,
              reject=True, reason="unsolved goals", fault=wrong_error_argument)
