"""Long divisions: packages that verify, and altered ones that must not.

    python3 -B scripts/test_core_division.py

The source is tests/core/small/Share.hence. The code divides in a loop by estimates from below. Each
estimate comes from the leading bits of both numbers, with the divisor's rounded up.

Two more sources divide by a constant, which needs no loop. In GrownPart.hence the quotient has two words, and in
SinceThen.hence the condition of the number holds a difference that must not be negative.

OwedSum.hence divides nothing: it compares a product of three words, which the other sources only have inside.
StockPlusOne.hence and ShareLessFee.hence divide by numbers of two words that come from storage or have a factor.
In WideRoot.hence the root of a product of two words starts at a number that can be 2^256.
In NextY.hence the divisor is a sum of two words less a word. PoolExit.hence needs no division: the code compares two
fractions, and the call fails where the fraction of an invariant would fall.
In Band.hence only a band of the width of the divisor fixes the quotient.
LeastField.hence and GreatestField.hence store the least and the greatest value that the invariants allow.
SharePaid.hence divides a sum of 257 bits times a weight by an unknown number. The quotient can need two words.
In WorthOfStakes.hence the dividend has three words, of which the last is at most 1. The code leaves out what is zero.
In WideByOneMore.hence it has three words, and the high word of the divisor is only the carry of a sum.
"""
from pathlib import Path
import json
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "untrusted"))
from core_suite import BEHAVIOR, DRIVER, FAST, accept, need, parallel, read_hex, reject, write_image

SOURCE = ROOT / "tests/core/small/Share.hence"
METHOD = "part(uint256,uint256,uint256,uint256)"
# OR, PUSH1 1, SHR, PUSH1 1, ADD: half of the leading bits, rounded up. With PUSH1 0 the estimate can be
# too large, for rare inputs only.
ROUNDED, SHORT = bytes.fromhex("1760011c600101"), bytes.fromhex("1760011c600001")

# What the code does, the source, its method, the old bytes and the new ones.
FAULTS = [
    # Replace ADDMOD by MULMOD in the radix or in the remainder of the complete dividend.
    ("a wrong radix", "Quot", "round(uint256,uint256,uint256)", "60015f1908", "60015f1909"),
    ("a wrong wide remainder", "Quot", "round(uint256,uint256,uint256)", "6044359108", "6044359109"),
    # PUSH1 231 SHL puts the last 25 bits of the high word above the lower word.
    ("a high word in the wrong place", "GrownPart", "part(uint256,uint256,uint256,uint256)", "60e71b", "60e61b"),
    # DUP1 TIMESTAMP SUB SWAP2 LT, after TIMESTAMP and the start, asks whether now is earlier than the start.
    ("a time before the start", "SinceThen", "bought(uint256)", "8042039110", "8042039111"),
    # PUSH1 254 SHL: the last two bits of the high word, for a division by 100.
    ("two bits in the wrong place", "SeizedPart", "seized(uint256,uint256)", "60fe1b", "60fd1b"),
    # DUP2 LT PUSH1 196: the carry of the sum, which is a word of its own in the product.
    ("a lost carry in a product of three words", "OwedSum", "covered(uint256,uint256,uint256,uint256,uint256,uint256)",
     "5f52811060c4", "5f52811160c4"),
    # PUSH1 1 DUP2 ADD SWAP1 DUP2 LT: the second word of the divisor, a field plus one.
    ("a lost carry in a divisor from a field", "StockPlusOne", "share(uint256)", "600181019081105f19", "600181019081115f19"),
    # PUSH1 100 DUP10 MUL SWAP7: what a round subtracts is the estimate times both factors of the divisor.
    ("a wrong factor of the divisor in a round", "ShareLessFee", "paidOut(uint256,uint256,uint256)", "11606489029603", "11606389029603"),
    # SHL PUSH2 257 SWAP1 SWAP2 SUB: the upper word of the start value, which only products from 2^510 on have.
    ("a start above one word at the wrong bit", "WideRoot", "root(uint256,uint256)", "1b610101909103", "1b610100909103"),
    # ADD SWAP5 SUB SWAP1 DUP5 LT ADD: the carry of the sum in the divisor.
    ("a carry of the divisor the wrong way round", "NextY", "nextY(uint256,uint256,uint256,uint256)", "01940390841001", "01940390841101"),
    ("rounded up although the division is exact", "Band", "grow(uint256)", "611387046001019111", "611388046001019111"),
    # MUL SWAP1 SWAP5 GT compares the two fractions by their products.
    ("two fractions compared the wrong way round", "PoolExit", "seed(uint256,uint256)", "02909411836710", "02909410836710"),
    # DUP3 LT DUP2 MUL: the carry of the sum times the weight.
    ("a carry where there is none", "SharePaid", "due(uint256,uint256,uint256,uint256,uint256)", "82108102", "82118102"),
    # PUSH1 1 ADD and PUSH1 3 DUP2 MUL, before the value moves to its bits: the stored values still satisfy every invariant.
    ("a value above the least one", "LeastField", "put(uint256)", "60010190600d1b", "60020190600d1b"),
    # Zero instead of three: below the other value in the slot the reader has to see that the wrong one fits.
    ("a value below the greatest one", "GreatestField", "put(uint256)", "60038102", "60008102"),
    # DUP3 LT ADD: the second carry of the sum, which makes the third word of the dividend.
    ("a wrong third word of the dividend", "WorthOfStakes", "worthOf(uint256,uint256,uint256,uint256)", "8210016004355f19", "8211016004355f19"),
    # SWAP2 DUP2 LT: the carry of the sum in the divisor, which is its whole second word.
    ("a carry as the high word of the divisor the wrong way round", "WideByOneMore", "part(uint256,uint256,uint256,uint256,uint256)",
     "918110928317", "918111928317"),
    # The borrow of the last difference decides whether a quotient of two words is accepted.
    ("a borrow the wrong way round", "SharePaid", "due(uint256,uint256,uint256,uint256,uint256)", "5f5211918216", "5f5210918216"),
]


def faults(tmp, name):
    """One package of the source, altered in every way that the list has for it."""
    source, folder = ROOT / f"tests/core/small/{name}.hence", Path(tmp) / name
    if name == "Quot":
        source = ROOT / "bench/studies/Quot.hence"
    accept(DRIVER, "build", source, folder, *FAST)
    code, creation = (read_hex(folder / f"{k}.hex") for k in ("runtime", "creation"))
    for i, (what, method, old, new) in enumerate((w, *rest) for w, n, *rest in FAULTS if n == name):
        old, new = bytes.fromhex(old), bytes.fromhex(new)
        need(code.count(old) == 1 and creation.count(code) == 1, f"'{what}' has no place in the code")
        altered = code.replace(old, new)
        bad = Path(shutil.copytree(folder, Path(tmp) / f"{name}-altered{i}"))
        write_image(bad, runtime=altered, creation=creation.replace(code, altered))
        reject(DRIVER, what, "verify", source, bad, *FAST, "--first", reasons=BEHAVIOR, methods=[method])


def estimates(tmp):
    good = Path(tmp) / "good"
    accept(DRIVER, "build", SOURCE, good)

    def altered(name):
        return shutil.copytree(good, Path(tmp) / name)

    def hinted(name, **changes):
        folder = altered(name)
        hints = json.loads((folder / "hints.json").read_text())
        loop, = (x for x in hints["loops"] if x.get("solver") == "division")
        need(all(loop[k] != v for k, v in changes.items()), f"'{name}' changes nothing")
        loop.update(changes)
        (folder / "hints.json").write_text(json.dumps(hints))
        return folder

    bad = altered("estimate")
    images = {}
    for image in ("runtime", "creation"):
        code = read_hex(bad / f"{image}.hex")
        need(code.count(ROUNDED) == 1, f"the {image} code does not round one estimate")
        images[image] = code.replace(ROUNDED, SHORT)
    write_image(bad, **images)
    reject(DRIVER, "an estimate from above", "verify", SOURCE, bad, "--first", *FAST, reasons={"condition"}, methods=[METHOD])
    reject(DRIVER, "one round too few", "verify", SOURCE, hinted("rounds", bound=2), "--first", *FAST,
           reasons={"condition"}, methods=[METHOD])
    reject(DRIVER, "an unknown rule", "verify", SOURCE, hinted("rule", solver="long"), reasons={"hints"})


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    names = list(dict.fromkeys(f[1] for f in FAULTS))
    with TemporaryDirectory(dir=ROOT / ".work", prefix="division-") as tmp:
        parallel([lambda: estimates(tmp), *(lambda n=n: faults(tmp, n) for n in names)], 2)
    print(f"division: {1 + len(names)} packages verified, {3 + len(FAULTS)} altered ones rejected")


if __name__ == "__main__":
    main()
