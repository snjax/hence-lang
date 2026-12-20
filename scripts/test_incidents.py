"""Check four DeFi accounting rules against correct and faulty implementations."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from test_affine_ranges import measure
from test_auto import WORK, auto, checked_image, literal, parse, sample, trial
from verify_auto import audit


def solvency(bad):
    collateral, headroom = 100, 20
    for amount in (21, 20, 1, 0, 101):
        spendable = collateral if bad else headroom
        ok = amount <= spendable
        if ok:
            collateral -= amount
            headroom = spendable - amount
        state = dict(collateral=collateral, debt=80, headroom=headroom, reserves=100-collateral)
        yield "donate", [amount], "success" if ok else "revert", None, state
        yield "backing", [], "success", collateral, state
        yield "donated", [], "success", 100-collateral, state


def burn(bad):
    cap = 2**256 - 1
    result = 0
    for amount, assets, shares in [(999, 1000, 2), (500, 1000, 2), (1, 1000, 2),
                                   (0, 1000, 2), (cap, cap, cap), (0, 0, 2),
                                   (1, 1, 0), (2, 1, 1), (1, cap, 1), (1, 1, cap),
                                   (cap-1, cap, cap-1), (cap-1, cap-1, cap)]:
        ok = amount <= assets and 0 < assets <= cap and 0 < shares <= cap
        if ok:
            # The faulty candidate also loses the high product word.
            n = amount * shares
            result, fraction = divmod(n & cap if bad else n, assets)
            if fraction and not bad:
                result += 1
        state = dict(burned=result)
        yield "quote", [amount, assets, shares], "success" if ok else "revert", None, state
        yield "sharesToBurn", [], "success", result, state


def ballot(bad):
    live, votes = 12, 0
    for method, args in [("deposit", [88]), ("vote", []), ("withdraw", [88]),
                         ("withdraw", [13]), ("vote", []), ("deposit", [2**256-1])]:
        ok = True
        if method == "vote":
            votes = live if bad else 12
        else:
            balance = live + (args[0] if method == "deposit" else -args[0])
            ok = 0 <= balance < 2**256
            if ok:
                live = balance
        state = dict(live=live, snapshot=12, votes=votes)
        yield method, args, "success" if ok else "revert", None, state
        yield "counted", [], "success", votes, state


def exercise(bad):
    remaining, first, second = 10, 0, 0
    for a, b in [(6, 6), (5, 5), (0, 0), (1, 0), (0, 4), (0, 1)]:
        ok = (max(a, b) if bad else a + b) <= remaining
        if ok:
            remaining -= b if bad else a + b
            first += a
            second += b
        state = dict(unspent=remaining, first=first, second=second)
        yield "exercise", [a, b], "success" if ok else "revert", None, state
        yield "remaining", [], "success", remaining, state


# Only the compiler sees these edits. Lean always receives the original source.
CASES = {
    "Solvency": (solvency, b"headroom -= amount\n    collateral = ?",
                 b"headroom = collateral - amount\n    collateral -= amount"),
    "ShareBurn": (burn, b"invariant burned * assets >= amount * shares\n    minimize burned",
                  b"burned = amount * shares / assets"),
    "Ballot": (ballot, b"votes = snapshot", b"votes = live"),
    "Exercise": (exercise, b"unspent -= a", b"require a <= unspent"),
}


def main(gas, out, case=None):
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        root = Path(tmp)
        for name in ([case] if case else CASES):
            cases, before, after = CASES[name]
            raw = sample("incidents/" + name)
            assert raw.count(before) == 1
            parsed = parse(raw)
            good = (out or root) / name
            good.mkdir(parents=True)
            auto.prepare(good, raw, parsed)
            audit(good, raw, parsed, create=True)
            bad = root / (name + "-invalid")
            trial(bad, name + " with fault", raw, candidate=raw.replace(before, after), reject=True)
            if gas:
                for folder in (good, bad):
                    measure(folder.name, raw, parsed, checked_image(folder, parsed),
                            literal(folder, "creation.hex", 49152), lambda _: cases(folder == bad))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gas", action="store_true", help="also run both versions on Anvil")
    parser.add_argument("--case", choices=CASES, help="run only the selected accounting rule")
    parser.add_argument("--out", type=Path, help="keep verified packages here")
    args = parser.parse_args()
    main(args.gas, args.out, args.case)
