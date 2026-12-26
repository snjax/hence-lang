"""The name of a method outside of the contract is a part of the claim.

    python3 -B scripts/test_core_outside.py

`look as step(): uint256` gives a method another name for everybody outside. The theorem speaks about calls of the bytecode,
so a package whose code answers to other names has to be refused, and also one whose code calls others by other names. Every
false package here is a verified package of a contract that differs from the source only in the names of its `abi` section.
"""
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "untrusted"), str(ROOT / "scripts")]
from core_suite import DRIVER, FAST, accept, need, reject

# Two methods that exchange their names. One stays open during a call.
SWAP = """interface Shop { sell(n: UInt): bool }
contract Swap {
  endpoint Other using Shop
  state count: uint64
  state shop: Other
  constructor(at: Other) { shop = at }
  external visit(n: UInt) {
    count += 1
    let ok = call shop.sell(n) during (look)
    require ok
  }
  external look(): UInt { return count }
  external step() { count += 2 }
  abi { ABI }
}
"""
# The names that it calls others by, and the callee that has them.
FEED = """contract Feed {
  state phase, rate: uint64
  external move(n: uint64) { phase = n rate = n }
  abi { view state = phase view speed = rate }
}
"""
READER = """import "Feed.hence"
interface Clocked { phase(): UInt }
contract Reader {
  endpoint Clock using Clocked certified Feed
  state clock: Clock
  state seen: UInt
  constructor(at: Clock) { clock = at }
  external look() { seen = call clock.phase() }
  abi { ABI }
}
"""


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / ".work", prefix="names-") as tmp:
        tmp = Path(tmp)

        def built(folder, name, text, abi, *others):
            place = tmp / folder
            place.mkdir()
            for x in others:
                shutil.copy(x, place)
            source = place / f"{name}.hence"
            source.write_text(text.replace("ABI", abi))
            pairs = [y for x in others for y in ("--callee", x, x.parent / "package")]
            return source, accept(DRIVER, "build", source, place / "package", *pairs), pairs

        def false(what, source, package, pairs=(), **expected):
            """The package with the source of another one in it, as somebody would hand it over who changed the names."""
            place = tmp / f"false-{what.replace(' ', '-')}"
            shutil.copytree(package, place)
            (place / "source.hence").write_text((source.parent / "package/source.hence").read_text())
            (place / "abi.json").write_text((source.parent / "package/abi.json").read_text())
            reject(DRIVER, what, "verify", source, place, *FAST, *pairs, **expected)

        plain, _, _ = built("plain", "Swap", SWAP, "")
        swapped, said, _ = built("swapped", "Swap", SWAP, "look as step(): uint256 step as look()")
        need([m["signature"] for m in said["methods"]] == ["visit(uint256)", "step()", "look()"], "the report has other names")
        # `step()` is the view now, so it answers during the call and `look()` does not.
        shut = {m["signature"]: [r["condition"] for r in m["reverts"] if "while a call" in r["condition"]] for m in said["methods"]}
        need("unless" in shut["step()"][0] and "unless" not in shut["look()"][0], "the report mixes the names up")
        false("two methods in exchange", swapped, plain.parent / "package", reasons={"condition"})
        false("two methods back again", plain, swapped.parent / "package", reasons={"condition"})

        feed, _, _ = built("feed", "Feed", FEED, "")
        reader, _, pairs = built("reader", "Reader", READER, "Clocked.phase as state(): uint64", feed)
        other, _, _ = built("other", "Reader", READER, "Clocked.phase as speed(): uint64", feed)
        false("a call by another name", reader, other.parent / "package", pairs, reasons={"condition"})
        # The callee has no method with the name of the source.
        lost = tmp / "lost"
        shutil.copytree(reader.parent, lost, ignore=shutil.ignore_patterns("package"))
        (lost / "Reader.hence").write_text(READER.replace("ABI", ""))
        reject(DRIVER, "a callee without the method", "build", lost / "Reader.hence", lost / "package", *pairs, reasons={"callee"})
        # The hashes of both names begin with the same four bytes.
        clash = tmp / "clash"
        clash.mkdir()
        (clash / "Swap.hence").write_text(SWAP.replace("ABI", "look as f130736(): uint256 step as f8491()"))
        reject(DRIVER, "two names with the same four bytes", "build", clash / "Swap.hence", clash / "package", reasons={"unrepresentable"})
    print("outside: three false packages with other names refused, a callee that has no method of the name, and two names for one selector")


if __name__ == "__main__":
    main()
