#!/usr/bin/env python3
"""Properties that follow from a specification, and claims that must stay open.
Usage: test_properties.py"""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from unittest import mock
import shutil
import subprocess
import sys
import tempfile

from simulate import World, load

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
import core_solvers

# Cases at the same time, and seconds for each command. Nothing outlives this script.
WORKERS, LIMIT = 4, 600
BOUND = ["setpriv", "--pdeathsig", "KILL"] if shutil.which("setpriv") else []
LEDGER, CELLAR = "examples/auto/ShareLedger.hence", "tests/core/round/Cellar/Cellar.hence"
FIELDS = "tests/core/spec/TwoFields.hence"
LENDER, POT = "examples/core/Lender.hence", "examples/core/Pot.hence"
FILES = ["examples/core/properties/ShareLedger.hence", "examples/core/properties/Allocation.hence"]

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
# The constructor stores the key of the entry that it writes, so the key gets another name during the proof.
KEPT = """contract Kept {
  entity Holder(owner: address) { balance: UInt }
  state minter: address
  state supply: UInt
  invariant sum(Holder.balance) == supply
  constructor(owner: address, initial: UInt) {
    require initial <= 100
    minter = owner
    Holder(owner).balance = initial
    supply = initial
  }
  external burn(amount: UInt) { Holder(caller).balance -= amount supply -= amount }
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

# Both keys are fields. They can hold the same address unless RULE and TEST exclude it, and then one entry gets both parts.
SPLIT = """contract Split {
  entity Partner(who: address) { due: UInt }
  state first, second: address
  state most: UInt
  RULE
  constructor(a: address, b: address) { TEST first = a second = b }
  external credit(n: UInt) { Partner(first).due += n Partner(second).due += n most += n }
}
"""
APART = SPLIT.replace("RULE", "invariant first != second").replace("TEST", "require a != b")
MAYBE = SPLIT.replace("RULE", "").replace("TEST", "")

# Two rewrite rules once undid each other forever at every quotient, so nothing with one was proved.
LEVY = """contract Levy {
  state held, owed, rate: UInt
  invariant rate <= 100
  constructor(share: UInt) { require share <= 100 held = 1000 rate = share }
  external take(amount: UInt) {
    let rest = held - amount
    let levy = rest * rate / 100
    held = rest - levy
    owed += levy
  }
}
"""

# Each of these claims needs a kind of fact that the search once left out: the type of what an event
# carries, a promise of growth, and that a solved field has the least value.
BELL = """contract Bell {
  state n: UInt
  event Rung(uint256)
  external ring(v: UInt) { n = v emit Rung(4 * v) }
}
"""
RATCHET = """contract Ratchet {
  state n, floor: UInt
  invariant nondecreasing(n)
  invariant floor <= n
  external set(v: UInt) { n = v }
}
"""
RESERVE = """contract Reserve {
  state owed, held: UInt
  invariant owed * 101 <= held * 100
  external lend(v: UInt) { owed += v held = min ? }
}
"""

# Numbers of two words. Lean evaluates 2^512 only on request.
PAIR = """contract Pair {
  state best: UInt
  external view product(a: UInt, b: UInt) = a * b
  external bid(n: UInt) { best = n / 2^256 }
  abi {
    product(uint256, uint256): ((uint256, uint256))
    bid((uint256, uint256))
  }
}
"""

# The coins are all keys of the table. So a method that clears it knows what the sum was, also without an invariant.
COINS = """contract Coins {
  enum Coin { a, b }
  state reserve: uint256[Coin]
  state held: uint256
  external add(k: Coin, n: UInt) { reserve[k] += n held += n }
  external clear() { reserve[a] = 0 LAST held = 0 }
}
"""
# The three ways to pay somebody.
PAYS = """contract Pays {
  state held, last: uint256
  external payable put() {
    require held + paid <= 1000
    held += paid
  }
  external take(n: UInt) {
    require n <= held
    held -= n
    send(caller, n)
  }
  external little(n: UInt) {
    require n <= held
    held -= n
    last = n
    send(caller, n) with 2300 gas
  }
  external open(n: UInt) {
    require n <= held
    held -= n
    send(caller, n) during (put)
  }
}
"""

# Source, contract, claims, and the entries where they fail, or none.
CLAIMS = [
    (KEPT, "Kept", "supply <= 100", set()),
    (KEPT, "Kept", "supply <= 99", {"constructor"}),
    (LEDGER, "ShareLedger", "nondecreasing(issued / assets)",
     {"mint(uint256,uint256)", "withdraw(uint256)", "redeem(uint256)"}),
    # The extra unit on both sides only helps if purchases and redemptions count it as well.
    (LEDGER, "ShareLedger", "nondecreasing((assets + 1) / (issued + 1))",
     {"mint(uint256,uint256)", "withdraw(uint256)", "redeem(uint256)"}),
    (LEDGER, "ShareLedger", "issued > 0", {"redeem(uint256)"}),
    (LEDGER, "ShareLedger", "sum(Member.units) == issued + 1", {"constructor"}),
    (LEDGER, "ShareLedger", "each m: Member, m.units <= issued issued <= 10^18", set()),
    (LEDGER, "ShareLedger", "each m: Member, m.units <= 5", {"mint(uint256,uint256)"}),
    (FIELDS, "TwoFields", "each p: Partner, p.due <= dues", set()),
    (FIELDS, "TwoFields", "each p: Partner, p.due <= 5", {"credit(uint256,uint256)", "move(uint256)"}),
    # It fails only if both partners are the same.
    (APART, "Split", "each p: Partner, p.due <= most", set()),
    (MAYBE, "Split", "each p: Partner, p.due <= most", {"credit(uint256)"}),
    # The key in the claim is a field as well.
    (MAYBE, "Split", "Partner(first).due <= 2 * most", set()),
    (MAYBE, "Split", "Partner(first).due <= most", {"credit(uint256)"}),
    (CELLAR, "Cellar", "nondecreasing((held + 1) / (issued + 1)) except (spoil)", set()),
    (CELLAR, "Cellar", "nondecreasing((held + 1) / (issued + 1))", {"spoil(uint256)"}),
    (CELLAR, "Cellar", "keeper != zero", set()),
    (LENDER, "Lender", "nondecreasing((assets + 1) / (total + 10^6)) each o: Owner, o.units <= total", set()),
    (TICKETS.replace("TRUST", "assumed PositivePrice"), "Tickets", "sold <= income", set()),
    (TICKETS.replace("TRUST", ""), "Tickets", "sold <= income", {"buy(uint256)"}),
    (WINDOW.replace("STEP", "2").replace("DOWN", "1"), "Window", "n == m", set()),
    (WINDOW.replace("STEP", "2").replace("DOWN", "0"), "Window", "n == m", {"leave()"}),
    (PAYS, "Pays", "held <= 1000", set()),
    (PAYS, "Pays", "last < 7", {"little(uint256)"}),
    (LEVY, "Levy", "held + owed <= 1000", set()),
    (LEVY, "Levy", "owed <= held", {"take(uint256)"}),
    (BELL, "Bell", "n < 2^254", set()),
    (BELL, "Bell", "n < 2^254 - 1", {"ring(uint256)"}),
    (RATCHET, "Ratchet", "nondecreasing(2 * n)", set()),
    (RATCHET, "Ratchet", "nondecreasing(n - floor)", set()),
    (RATCHET, "Ratchet", "nondecreasing((n + 1) / (n - floor + 1))", {"set(uint256)"}),
    (RESERVE, "Reserve", "held * 100 <= owed * 101 + 99", set()),
    (RESERVE, "Reserve", "held * 100 <= owed * 101 + 50", {"lend(uint256)"}),
    (COINS.replace("LAST", "reserve[b] = 0"), "Coins", "sum(reserve) == held", set()),
    (COINS.replace("LAST", ""), "Coins", "sum(reserve) == held", {"clear()"}),
    (PAIR, "Pair", "best < 2^256", set()),
    (PAIR, "Pair", "best < 2^256 - 1", {"bid((uint256,uint256))"}),
]
# Contracts for which packages are built. Meter and Other differ in one number. Caller has the
# storage of Meter and runs foreign code in the middle of a method.
METER = """contract Meter {
  state total, used: uint256
  external add(n: UInt) { total += n }
  external use(n: UInt) { require used + n <= total used += STEP * n }
}
"""
CALLER = """contract Caller {
  interface Bell { ring() }
  endpoint Door using Bell
  state total, used: uint256
  external add(n: UInt) { total += n }
  external use(bell: Door, n: UInt) { require used + n <= total used += n call bell.ring() }
}
"""
PACKAGES = {"Meter": METER.replace("STEP", "1"), "Other": METER.replace("STEP", "0"), "Caller": CALLER}
# How the report prints a claim.
NAMES = [("nondecreasing(issued)", "nondecreasing(issued)"), ("nondecreasing(assets / issued)", "nondecreasing(assets / issued)")]
# Property, and a part of the message.
REJECTED = [
    ("property P of Nobody { issued > 0 }", "unknown contract Nobody"),
    ("property P of ShareLedger { }", "P is empty"),
    ("property P of ShareLedger { caller != zero }", "and caller is not one of them"),
    ("property P of ShareLedger { now > 0 }", "and now is not one of them"),
    ("property P of ShareLedger { shares > 0 }", "unknown name shares"),
    ("property P of ShareLedger { nondecreasing(assets / issued) except (burn) }", "ShareLedger has no method burn"),
    ("property P of ShareLedger { nondecreasing(assets / issued) except (totalAssets) }", "is a view and changes nothing"),
    ("property P of ShareLedger { issued <= cap except (mint) }", "only nondecreasing has exceptions"),
    ("property P of ShareLedger { issued = ? }", "a condition compares two values with =="),
    ("property P of ShareLedger { issued > 0 } property P of ShareLedger { issued > 0 }", "property P is declared twice"),
]


def command(*parts):
    return subprocess.run([*BOUND, *parts], cwd=ROOT, capture_output=True, text=True, timeout=LIMIT)


def prove(path, *options):
    """The run with its reports, or with the reasons of a refusal in `refused`."""
    run = command(sys.executable, ROOT / "scripts/core_property.py", "--json", *options, path)
    said = json.loads(run.stdout) if run.stdout else []
    refused = type(said) is dict
    run.refused = "\n".join(o["goal"] for o in said["open"]) if refused else ""
    if refused:
        run.stderr += run.refused
    return run, [] if refused else said


def importing(tmp, source, text):
    """A file with `text` in its second line, about the contract in `source`."""
    (tmp / "Source.hence").write_text((ROOT / source).read_text() if source.endswith(".hence") else source)
    path = tmp / "Property.hence"
    path.write_text(f'import "Source.hence"\n{text}\n')
    return path


# Each case has a directory of its own and yields what went wrong.

def whole_file(tmp, file):
    run, reports = prove(file)
    if run.returncode or any(r["status"] != "proved" for r in reports):
        yield f"{file}: {run.stderr or [r['open'] for r in reports]}"
    # Compiled code reads the source, and the report also names what solvers have answered.
    elif not all(r["native"] and type(r["solvers"]) is list for r in reports):
        yield f"{file}: the report does not say what the proofs rest on"


def claim(tmp, source, contract, claims, expected):
    run, reports = prove(importing(tmp, source, f"property P of {contract} {{ {claims} }}"))
    got = {o["entry"] for r in reports for o in r["open"]}
    # A false claim comes with numbers, and only the assumed price is listed as assumed.
    shown = all(o["example"] for r in reports for o in r["open"])
    assumed = [a["name"] for r in reports for a in r["assumptions"]]
    # After the first example no proof is tried, so other methods that break the claim can be missing.
    if not reports or not got <= expected or bool(got) != bool(expected) or (run.returncode == 0) != (not expected) or not shown or (
            assumed != (["PositivePrice"] if "assumed PositivePrice" in (tmp / "Source.hence").read_text() else [])):
        yield f"{claims}\n    expected: {expected or 'proved'}\n    got: {got or run.stderr or reports}"
    elif "except" in claims and "except (spoil(uint256))" not in reports[0]["claims"][0]["text"]:
        yield "the report leaves out the exceptions"


def rejected(tmp, text, expected):
    run, _ = prove(importing(tmp, LEDGER, text))
    if run.returncode != 3 or "line 2: " not in run.refused or expected not in run.refused:
        yield f"{text}\n    expected: {expected}\n    got: {run.stderr or run.stdout}"


def named(tmp, text, expected):
    """The report repeats a claim as it was written."""
    _, reports = prove(importing(tmp, LEDGER, f"property P of ShareLedger {{ {text} }}"))
    if [c["text"] for r in reports for c in r["claims"]] != [expected]:
        yield f"{text}\n    got: {reports}"


def packaged(tmp, name):
    """The same claims about bytecode, and a package of another contract."""
    about = "Meter" if name == "Other" else name
    for contract in {about, name}:
        (tmp / f"{contract}.hence").write_text(PACKAGES[contract])
    run = command(sys.executable, ROOT / "scripts/core.py", "build", tmp / f"{name}.hence", tmp / name)
    if run.returncode:
        yield f"package {name}: {run.stdout}{run.stderr}"
        return
    path = tmp / "Property.hence"
    path.write_text(f'import "{about}.hence"\nproperty P of {about} {{ nondecreasing(total) used <= total }}\n')
    run, reports = prove(path, "--package", tmp / name)
    if name == about:
        if run.returncode or [r["status"] for r in reports] != ["proved"] or "package" not in reports[0] or reports[0]["limits"]:
            yield f"a property of a package\n    got: {run.stderr or reports}"
        # The proof of the claims alone rests on one result of compiled code, the reading of the source.
        elif len(reports[0]["native"]) < 3:
            yield f"a property of a package does not say what its certificate rests on\n    got: {reports[0]['native']}"
    elif run.returncode != 3 or reports or "the package was built from another Meter" not in run.refused:
        yield f"a package of another contract\n    got: {run.stderr or reports}"


def placed(tmp):
    """The mathematics of this package is in a library, so the claims depend on the account of that library as well."""
    source, package, path = ROOT / "tests/core/small/SharedRoot.hence", tmp / "SharedRoot", tmp / "Property.hence"
    (tmp / "SharedRoot.hence").write_text(source.read_text())
    path.write_text('import "SharedRoot.hence"\nproperty Small of SharedRoot { root <= 10^15 }\n')
    run = command(sys.executable, ROOT / "scripts/core.py", "build", tmp / "SharedRoot.hence", package, "--library", "0xabc123")
    if run.returncode:
        yield f"package SharedRoot: {run.stdout}{run.stderr}"
        return
    run, reports = prove(path, "--package", package)
    if run.returncode or [r["status"] for r in reports] != ["proved"] or "runtime code of the library or no code at all" not in (reports[0]["limits"] or ""):
        yield f"a package with a library\n    got: {run.stderr or reports}"


def empty(tmp):
    """Every claim holds for a contract that cannot be created, so no property may be stated for such a package."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import core
    source, package, path = tmp / "Never.hence", tmp / "Never", tmp / "Property.hence"
    source.write_text("contract Never {\n  state a: UInt\n  constructor() { require 1 == 2 }\n  external put(n: UInt) { a = n }\n}\n")
    path.write_text('import "Never.hence"\nproperty P of Never { a < 5 && a > 5 }\n')
    # A build refuses this contract. These are its files without any check, and the hints claim an example.
    claimed = {"example": {"arguments": [], "value": 0, "time": 1, "sender": 1}, "methods": [], "storage": {}}
    with mock.patch.object(core, "verify", return_value=claimed):
        core.build(source, package, core.BLOCK)
    run, _ = prove(path, "--package", package)
    if run.returncode != 3 or "no creation of Never that succeeds was found" not in run.stdout + run.stderr:
        yield f"a property of a contract that cannot be created\n    got: {run.stderr or run.stdout}"


def alone(tmp):
    """Nobody can create Lost, and every call of Broken breaks its invariant. Without a package any claim is
    proved for them, and the answer says what such a proof is worth."""
    path = tmp / "Property.hence"
    for name, body, claims in (
            ("Lost", "state a: UInt constructor(n: UInt) { require n > 5 && n < 3 a = n }", "a < 5 && a > 5"),
            ("Broken", "state a: UInt invariant a <= 9 external put() { a = 10 }", "a == 0")):
        (tmp / f"{name}.hence").write_text(f"contract {name} {{ {body} }}\n")
        path.write_text(f'import "{name}.hence"\nproperty P of {name} {{ {claims} }}\n')
        run, reports = prove(path)
        if run.returncode or len(reports) != 1 or "about the specification only" not in (reports[0]["limits"] or ""):
            yield f"{name} without a package\n    got: {run.stderr or reports}"
    run = command(sys.executable, ROOT / "scripts/core_property.py", path)
    if run.returncode or run.stdout.count("This is about the specification only.") != 1:
        yield f"the answer as text\n    got: {run.stderr or run.stdout}"


def timed(tmp):
    """The package of Pause exists only with a limit for block times, and the claims then have the same limit."""
    source, package, path = ROOT / "tests/core/small/Pause.hence", tmp / "Pause", tmp / "Property.hence"
    (tmp / "Pause.hence").write_text(source.read_text())
    path.write_text('import "Pause.hence"\nproperty Later of Pause { nondecreasing(end) }\n')
    run = command(sys.executable, ROOT / "scripts/core.py", "build", tmp / "Pause.hence", package, "--clock", "64")
    if run.returncode:
        yield f"package Pause: {run.stdout}{run.stderr}"
        return
    run, reports = prove(path, "--package", package, "--clock", "64")
    if run.returncode or [(r["status"], r["package"]["clock"]) for r in reports] != [("proved", 64)] or "below 2^64 seconds" not in reports[0]["limits"]:
        yield f"a package with a limit for block times\n    got: {run.stderr or reports}"
    run, reports = prove(path, "--package", package)
    if run.returncode != 3 or reports or "timestamp + 5184000" not in run.stderr:
        yield f"the same package without the limit\n    got: {run.stderr or reports}"
    run, reports = prove(path, "--clock", "64")
    if run.returncode != 2 or reports or "belongs to a --package" not in run.stderr:
        yield f"a limit for block times without a package\n    got: {run.stderr or reports}"


def limited(tmp):
    """A search that ends at its limit says nothing about the claim, and the answer as text says so. The budget is tiny here."""
    import core
    import core_property
    path, lean = importing(tmp, LEDGER, "property P of ShareLedger { issued <= issued + assets }"), core.lean
    with mock.patch.object(core, "lean", lambda *args, **more: lean("-Dweak.hence.property.effort=1", *args, **more)):
        text = "\n".join(x for r in core_property.prove(path) for x in core_property.show(r))
    if "P of ShareLedger: open" not in text or "is not proved, because the search hit its limit, in " not in text or "fails in" in text:
        yield f"a search with a tiny budget\n    got: {text}"


# The prover once gave numbers for each of these, and they broke another rule or not the claim.
PARTS = """contract Parts {
  entity Plan(owner: address) { total, released: uint256 }
  state totals, released: uint256
  invariant sum(Plan.total) == totals
  invariant sum(Plan.released) == released
  invariant each p: Plan, p.released <= p.total
  external grant(n: UInt) { Plan(caller).total += n totals += n }
  external release(n: UInt) {
    let me = Plan(caller)
    require me.released + n <= me.total
    me.released += n
    released += n
  }
}
"""
TEAMS = """contract Teams {
  entity Holder(owner: address) { shares: uint256 }
  state team, pool: address
  invariant Holder(team).shares <= 5
  constructor(a: address, b: address) { require a != b team = a pool = b }
  external tick() { Holder(caller).shares = 0 }
}
"""


DEALS = """contract Deals {
  entity Deal(id: UInt) { amount: uint256 }
  state count, held: uint256
  external open(n: UInt) {
    let d = Deal(count)
    d.amount = n
    count += 1
    held += n
  }
  external close(d: Deal) {
    held -= d.amount
    d.amount = 0
  }
}
"""


def reached(tmp):
    """`Held` is true, because a number above the counter has no amount yet. The prover does not know this, and its example starts
    from a deal under such a number. The claim must not be said to fail. The others fail, with calls that anybody can repeat."""
    path = importing(tmp, DEALS, """property Held of Deals { sum(Deal.amount) == held }
property Few of Deals { held <= 1000 }
property Rises of Deals { nondecreasing(held) }
property Both of Deals {
  sum(Deal.amount) == held
  each d: Deal, count > d || d.amount == 0
}""")
    run, reports = prove(path)
    found = {r["name"]: (r["status"], [(o["entry"], bool(o["example"]), bool(o["history"])) for o in r["open"]]) for r in reports}
    if run.returncode != 3 or found != {"Held": ("open", [("open(uint256)", True, False)]), "Few": ("open", [("open(uint256)", True, True)]),
                                        "Rises": ("open", [("close(uint256)", True, True)]), "Both": ("proved", [])}:
        yield f"examples with and without a history\n    got: {run.stderr or found}"
    said = command(sys.executable, ROOT / "scripts/core_property.py", path).stdout.split("Few of Deals")[0]
    if "Deal.amount[count] 1" not in said or "is not proved in open(uint256)" not in said or "One call would break it from this state" not in said or "fails in" in said:
        yield f"an example without a history as text\n    got: {said}"


def repeated(tmp):
    """Calls that break a claim, without the prover. A state that needs an answer nobody can know is no history."""
    import core_history
    (tmp / "Free.hence").write_text("""interface Token {
  transfer(to: address, n: UInt): bool
}
contract Free {
  endpoint Coin using Token
  state token: Coin
  state free, reserved, fees: UInt
  constructor(t: Coin) { token = t free = 10 }
  invariant free + reserved + fees == 10
  external allocate(n: UInt, fee: UInt) {
    require n + fee <= free
    free -= n + fee
    reserved += n
    fees = ?
    let sent = call token.transfer(caller, n)
    require sent
  }
}
""")
    spec = load(str(tmp / "Free.hence"))
    claims = [{"line": n, "rule": ["holds", ["le", ["read", table, []], most]]} for n, table, most in (("20", "fees", 4), ("21", "reserved", 10))]
    entry = "allocate(uint256,uint256)"
    [found] = core_history.search([[spec, claims, [["20", entry], ["21", entry]], [], []]])
    if found.keys() != {("20", entry)} or not core_history.breaks(spec, claims[0], found["20", entry]):
        yield f"calls that break a claim\n    got: {found}"
    short = found["20", entry]
    if any(core_history.breaks(spec, claims[0], short[:i] + short[i + 1:]) for i in range(1, len(short) - 1)):
        yield f"calls that are not needed\n    got: {short}"
    if core_history.breaks(spec, claims[1], short):
        yield "a true claim that these calls break"
    # Only one start succeeds, and nobody would guess it.
    (tmp / "Odd.hence").write_text("contract Odd {\n  state n: UInt\n  constructor(a: UInt) { require a % 1000003 == 77 && a > 10^9 n = a }\n}\n")
    odd, claim, at = load(str(tmp / "Odd.hence")), {"line": 9, "rule": ["holds", ["lt", ["read", "n", []], 1000]]}, [9, "constructor"]
    start = {"a": 1000003 * 5000 + 77, "caller": 0}
    if [[*x] for x in core_history.search([[odd, [claim], [at], [], [start]], [odd, [claim], [at], [], []]])] != [[(9, "constructor")], []]:
        yield "the example of a constructor"
    with mock.patch.object(core_history, "SECONDS", -5):
        if core_history.search([[spec, claims, [["20", entry]], [], []]]) != [{}]:
            yield "a search without an end"


def pretended(tmp, source, contract, text):
    """The claim is true and not proved. Numbers that do not break it are no example, and the answer says that there is none."""
    path = importing(tmp, source, f"property P of {contract} {{ {text} }}")
    run, reports = prove(path)
    if run.returncode != 3 or [r["status"] for r in reports] != ["open"] or any(o["example"] for o in reports[0]["open"]):
        yield f"{text}: an example that is none\n    got: {run.stderr or reports}"
    run = command(sys.executable, ROOT / "scripts/core_property.py", path)
    if run.returncode != 3 or "No example was found" not in run.stdout or "fails in" in run.stdout:
        yield f"{text} as text\n    got: {run.stderr or run.stdout}"


def told(tmp, source, contract, text):
    """The claim is true and proved. The prover once lost that two fields with one address contradict another rule."""
    run, reports = prove(importing(tmp, source, f"property P of {contract} {{ {text} }}"))
    if run.returncode != 0 or [r["status"] for r in reports] != ["proved"]:
        yield f"{text}: not proved\n    got: {run.stderr or reports}"


def played(tmp):
    """Which numbers count as an example, without the prover. Trouble in the evaluation means no and nothing more."""
    import core_example
    (tmp / "Few.hence").write_text("""contract Few {
  entity Holder(owner: address) { units: uint256 }
  state supply, high: uint256
  invariant sum(Holder.units) == supply
  invariant each h: Holder, h.units <= 5
  invariant nondecreasing(1 / (high + 1))
  external put(n: UInt) { require Holder(caller).units + n <= 5 Holder(caller).units += n supply += n }
}
""")
    spec, claim = load(str(tmp / "Few.hence")), {"line": 10, "rule": ["holds", ["le", ["read", "supply", []], 12]]}
    case = lambda supply, n, more=0: [spec, [claim], claim, "put(uint256)", {"call": [["caller", "1"], ["n", str(n)]], "state": [
        ["high", "7", None], ["supply", str(supply), str(supply + n + more)], ["Holder.units[caller]", "0", str(n)]]}]
    # The rest of 12 units needs three other holders, because nobody may have more than five.
    broken = [spec, [claim], claim, "nothing()", {"call": [], "state": []}]
    got = core_example.confirmed([case(12, 1), case(3, 1), case(13, 1), broken, case(12, 6), case(12, 2)])
    if got != [True, False, False, False, False, True]:
        yield f"examples that are played\n    got: {got}"
    (tmp / "Pot.hence").write_text("""contract Pot {
  state held: uint256
  external payable fund() { require self.balance <= 5 held += paid }
}
""")
    pot, most = load(str(tmp / "Pot.hence")), {"line": 6, "rule": ["holds", ["le", ["read", "held", []], 5]]}
    pays = lambda n, **known: [pot, [most], most, "fund()", {"call": [["caller", "1"], ["paid", str(n)], *known.items()],
                                                              "state": [["held", "3", str(3 + n)]]}]
    # What a call pays is already a part of the balance, whether the example names it or not.
    got = core_example.confirmed([pays(4), pays(6), pays(6, balance="3"), pays(4, balance="5"), pays(4, balance="7")])
    if got != [True, False, False, True, False]:
        yield f"examples that pay\n    got: {got}"
    with mock.patch.object(core_example, "SECONDS", 0.001):
        if core_example.confirmed([case(12, 1)]) != [False]:
            yield "an evaluation without an end"


def beside(tmp):
    """The certificate of a contract would not mention a property in its source."""
    path = tmp / "Property.hence"
    path.write_text((ROOT / LEDGER).read_text() + "\nproperty P of ShareLedger { issued > 0 }\n")
    run = command("lake", "env", "lean", "--run", "scripts/core_spec.lean", path)
    if run.returncode != 1 or "a property needs a file of its own" not in run.stderr:
        yield f"a property beside a contract\n    got: {run.stderr or run.stdout}"


def shares(tmp):
    """What `nondecreasing(assets / issued)` does not promise. The price of 17 / 5 ends with the
    last share, and the next five shares can be bought for nothing."""
    w = World()
    a = w.deploy(load(LEDGER), 1)
    price = lambda: (w.call(1, a, "totalAssets"), w.call(1, a, "totalUnits"))
    seen = [price()]
    for call in (("redeem", 5), ("mint", 5, 0)):
        w.call(1, a, *call)
        seen.append(price())
    if seen != [(17, 5), (0, 0), (0, 5)]:
        yield f"five shares: {seen}"


def listed(tmp):
    """test_claims.py must not pass without comparing anything, and must say so before any proof.
    Two cases compare a result and have to prove the rule for this."""
    script, known = ROOT / "tests/core/spec/test_claims.py", ("examples/auto/Booking.hence", "examples/auto/Grant.hence")
    full = json.loads((ROOT / "tests/core/spec/claims.json").read_text())
    without = {s: x for s, x in full.items() if s != known[1]}
    tries = ("a rule that moved to another line", "a rule with a worse result")
    for name, store, args, code, expected in (
            ("a missing list", None, (), 1, "is missing or empty"),
            ("an empty list", {}, (), 1, "is missing or empty"),
            ("a source without an entry", without, (), 1, f"{known[1]}: has rules and no stored results"),
            ("a chosen source without an entry", without, known, 1, f"{known[1]}: has rules and no stored results"),
            ("an entry without a source", {**full, "examples/Nothing.hence": ["3 proved"]}, (), 1, "examples/Nothing.hence: has stored results and no rules"),
            ("a new rule in a known source", {**full, known[1]: []}, ("--stored", *known), 1, f"{known[1]}: has 1 rules and 0 stored results"),
            ("a rule that moved to another line", {**full, known[1]: ["99 proved"]}, known[1:], 0, "moved, please store it"),
            ("a rule with a worse result", {**full, known[1]: ["99 refuted"]}, known[1:], 1, "WORSE"),
            ("nothing to check", full, ("tests/formula/Average.hence",), 1, "none of these sources has a rule"),
            ("a complete list", full, ("--stored", *known), 0, "2 sources, 2 rules, 0 sources have changed")):
        path = tmp / f"{name.replace(' ', '_')}.json"
        if store is not None:
            path.write_text(json.dumps(store))
        run = command(sys.executable, "-B", script, "--store", path, *args)
        if run.returncode != code or expected not in run.stdout + run.stderr or (" proved (" in run.stdout) != (name in tries):
            yield f"{name}\n    expected: {expected}\n    got: {run.returncode} {run.stderr or run.stdout}"


def check(case):
    test, *about = case
    try:
        with tempfile.TemporaryDirectory() as tmp:
            return list(test(Path(tmp), *about))
    except subprocess.TimeoutExpired:
        return [f"{test.__name__} {about}: no result within {LIMIT} s"]


def main():
    core_solvers.find()
    cases = [(whole_file, x) for x in FILES] + [(claim, *x) for x in CLAIMS] + [(rejected, *x) for x in REJECTED] + [
        (named, *x) for x in NAMES] + [(packaged, x) for x in PACKAGES] + [(beside,), (limited,), (played,), (reached,), (repeated,), (pretended, PARTS, "Parts", "released <= totals"),
        (told, TEAMS, "Teams", "team != pool"), (empty,), (alone,), (timed,), (placed,), (shares,), (listed,)]
    with ThreadPoolExecutor(WORKERS) as pool:
        failures = [x for found in pool.map(check, cases) for x in found]
    for x in failures:
        print("FAIL", x)
    print(f"{len(FILES)} files, {len(CLAIMS)} claims, {len(REJECTED) + 1} rejected sources, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
