#!/usr/bin/env python3
"""Properties that follow from a specification, and claims that must stay open.
Usage: test_properties.py"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from simulate import World, load

ROOT = Path(__file__).resolve().parents[3]
LEDGER, CELLAR = "examples/auto/ShareLedger.hence", "tests/core/round/Cellar/Cellar.hence"
LENDER, POT = "examples/core/Lender.hence", "examples/core/Pot.hence"
FILES = ["examples/core/properties/ShareLedger.hence"]

# A price that nobody has proved to be positive, and a fact that needs it.
TICKETS = """interface Feed { view price(): UInt }
assumption PositivePrice of Feed { price() > 0 }
contract Tickets {
  endpoint Source using Feed TRUST
  state feed: Source
  state sold, income: uint256
  constructor(source: Source) { feed = source }
  external payable buy(count: UInt) {
    let price = call feed.price()
    require paid == count * price
    sold += count
    income += paid
  }
}
"""
# While a call waits, others may use the open method.
WINDOW = """contract Window {
  interface Client { visit() }
  endpoint Guest using Client
  state n, m: UInt
  invariant n <= 100 && m <= 100
  external enter(g: Guest) {
    require n < 90
    n += 1
    m += 1
    call g.visit() during (leave)
    require n < 90
    m += STEP
    n += STEP
  }
  external leave() { n -= 1 m -= DOWN }
}
"""

# Source, contract, claims, and the entries where they fail, or none.
CLAIMS = [
    (LEDGER, "ShareLedger", "nondecreasing(issued / assets)",
     {"mint(uint256,uint256)", "withdraw(uint256)", "redeem(uint256)"}),
    # The extra unit on both sides only helps if purchases and redemptions count it as well.
    (LEDGER, "ShareLedger", "nondecreasing((assets + 1) / (issued + 1))",
     {"mint(uint256,uint256)", "withdraw(uint256)", "redeem(uint256)"}),
    (LEDGER, "ShareLedger", "issued > 0", {"redeem(uint256)"}),
    (LEDGER, "ShareLedger", "sum(Member.units) = issued + 1", {"constructor"}),
    (LEDGER, "ShareLedger", "each m: Member, m.units <= issued issued <= 10^18", set()),
    (LEDGER, "ShareLedger", "each m: Member, m.units <= 5", {"mint(uint256,uint256)"}),
    (CELLAR, "Cellar", "nondecreasing((held + 1) / (issued + 1)) except (spoil)", set()),
    (CELLAR, "Cellar", "nondecreasing((held + 1) / (issued + 1))", {"spoil(uint256)"}),
    (CELLAR, "Cellar", "keeper != zero", set()),
    (LENDER, "Lender", "nondecreasing((assets + 1) / (total + 1)) each o: Owner, o.units <= total", set()),
    (TICKETS.replace("TRUST", "assumed PositivePrice"), "Tickets", "sold <= income", set()),
    (TICKETS.replace("TRUST", ""), "Tickets", "sold <= income", {"buy(uint256)"}),
    (WINDOW.replace("STEP", "2").replace("DOWN", "1"), "Window", "n == m", set()),
    (WINDOW.replace("STEP", "2").replace("DOWN", "0"), "Window", "n == m", {"leave()"}),
]
# Contracts for which packages are built. They differ in one number.
METER = """contract Meter {
  state total, used: uint256
  external add(n: UInt) { total += n }
  external use(n: UInt) { require used + n <= total used += STEP * n }
}
"""
PACKAGES = {"Meter": METER.replace("STEP", "1"), "Other": METER.replace("STEP", "0")}
# How the report prints a claim.
NAMES = [("nondecreasing(issued)", "nondecreasing(issued)"), ("nondecreasing(assets / issued)", "nondecreasing(assets / issued)")]
# Property, and a part of the message.
REJECTED = [
    ("property P of Nobody { issued > 0 }", "unknown contract Nobody"),
    ("property P of ShareLedger { }", "P is empty"),
    ("property P of ShareLedger { caller != zero }", "an invariant cannot depend on the caller or the time"),
    ("property P of ShareLedger { now > 0 }", "an invariant cannot depend on the caller or the time"),
    ("property P of ShareLedger { shares > 0 }", "unknown name shares"),
    ("property P of ShareLedger { nondecreasing(assets / issued) except (burn) }", "ShareLedger has no method burn"),
    ("property P of ShareLedger { nondecreasing(assets / issued) except (totalAssets) }", "is a view and changes nothing"),
    ("property P of ShareLedger { issued <= cap except (mint) }", "only nondecreasing has exceptions"),
    ("property P of ShareLedger { issued = ? }", "expected"),
    ("property P of ShareLedger { issued > 0 } property P of ShareLedger { issued > 0 }", "property P is declared twice"),
]


def prove(path, *options):
    run = subprocess.run([sys.executable, ROOT / "scripts/core_property.py", "--json", *options, path], cwd=ROOT,
                         capture_output=True, text=True)
    return run, json.loads(run.stdout) if run.stdout else []


def main():
    failures = []
    for file in FILES:
        run, reports = prove(file)
        if run.returncode or any(r["status"] != "proved" for r in reports):
            failures.append(f"{file}: {run.stderr or [r['open'] for r in reports]}")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Property.hence"
        for source, contract, claims, expected in CLAIMS:
            base = (ROOT / source).read_text() if source.endswith(".hence") else source
            (Path(tmp) / "Source.hence").write_text(base)
            path.write_text(f'import "Source.hence"\nproperty P of {contract} {{ {claims} }}\n')
            run, reports = prove(path)
            got = {o["entry"] for r in reports for o in r["open"]}
            # A false claim comes with numbers, and only the assumed price is listed as assumed.
            shown = all(o["example"] for r in reports for o in r["open"])
            assumed = [a["name"] for r in reports for a in r["assumptions"]]
            # After the first example no proof is tried, so other methods that break the claim can be missing.
            if not reports or not got <= expected or bool(got) != bool(expected) or (run.returncode == 0) != (not expected) or not shown or (
                    assumed != (["PositivePrice"] if "assumed PositivePrice" in base else [])):
                failures.append(f"{claims}\n    expected: {expected or 'proved'}\n    got: {got or run.stderr or reports}")
            if "except" in claims and "except (spoil(uint256))" not in reports[0]["claims"][0]["text"]:
                failures.append("the report leaves out the exceptions")
        (Path(tmp) / "Source.hence").write_text((ROOT / LEDGER).read_text())
        for text, expected in REJECTED:
            path.write_text(f'import "Source.hence"\n{text}\n')
            run, _ = prove(path)
            if run.returncode != 3 or "Property.hence: line 2: " not in run.stderr or expected not in run.stderr:
                failures.append(f"{text}\n    expected: {expected}\n    got: {run.stderr or run.stdout}")
        # The report repeats a claim as it was written.
        for text, expected in NAMES:
            path.write_text(f'import "Source.hence"\nproperty P of ShareLedger {{ {text} }}\n')
            _, reports = prove(path)
            if [c["text"] for r in reports for c in r["claims"]] != [expected]:
                failures.append(f"{text}\n    got: {reports}")
        # The same claims about bytecode, and a package of another contract.
        for name, contract in PACKAGES.items():
            (Path(tmp) / f"{name}.hence").write_text(contract)
            run = subprocess.run([sys.executable, ROOT / "scripts/core.py", "build", Path(tmp) / f"{name}.hence", Path(tmp) / name],
                                 cwd=ROOT, capture_output=True, text=True)
            if run.returncode:
                failures.append(f"package {name}: {run.stdout}{run.stderr}")
        path.write_text('import "Meter.hence"\nproperty P of Meter { nondecreasing(total) used <= total }\n')
        run, reports = prove(path, "--package", Path(tmp) / "Meter")
        if run.returncode or [r["status"] for r in reports] != ["proved"] or "package" not in reports[0]:
            failures.append(f"a property of a package\n    got: {run.stderr or reports}")
        run, reports = prove(path, "--package", Path(tmp) / "Other")
        if run.returncode != 3 or reports or "is not a package of the contract" not in run.stderr:
            failures.append(f"a package of another contract\n    got: {run.stderr or reports}")
        # The certificate of a contract would not mention a property in its source.
        path.write_text((ROOT / LEDGER).read_text() + "\nproperty P of ShareLedger { issued > 0 }\n")
        run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", path], cwd=ROOT,
                             capture_output=True, text=True)
        if run.returncode != 1 or "a property needs a file of its own" not in run.stderr:
            failures.append(f"a property beside a contract\n    got: {run.stderr or run.stdout}")
    # What `nondecreasing(assets / issued)` does not promise. The price of 17 / 5 ends with the
    # last share, and the next five shares can be bought for nothing.
    w = World()
    a = w.deploy(load(LEDGER), 1)
    price = lambda: (w.call(1, a, "totalAssets"), w.call(1, a, "totalUnits"))
    seen = [price()]
    for call in (("redeem", 5), ("mint", 5, 0)):
        w.call(1, a, *call)
        seen.append(price())
    if seen != [(17, 5), (0, 0), (0, 5)]:
        failures.append(f"five shares: {seen}")
    for x in failures:
        print("FAIL", x)
    print(f"{len(FILES)} files, {len(CLAIMS)} claims, {len(REJECTED) + 1} rejected sources, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
