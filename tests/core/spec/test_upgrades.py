"""Declarations of upgrades: what they do to states that calls can reach, what the prover says about them,
which sources are refused, and which correct ones the compiler does not support yet. The simulator does not know the prover and tries the declared function on examples."""
import copy, json, random, subprocess, sys, tempfile
from pathlib import Path

from simulate import ROOT, Revert, Stuck, World, load_version

sys.path[:0] = str(ROOT / "scripts"), str(ROOT)
from core import core_solvers, joined, quote, specification

FOLDER = ROOT / "examples/core/upgrade"
LINES = {"Member.points": "old.Member.points", "supply": "old.total", "basisPoints": "100 * old.percent",
         "admin": "old.manager", "successor": "zero"}
PHASES = """contract Old {
  upgradeable by keeper
  enum Phase { Open, Closed }
  enum Coin { A, B }
  state keeper: address
  state phase: Phase
  state held: UInt[Coin]
  state seen: UInt
  constructor() { keeper = msg.sender }
}
"""


def first(change=lambda s: s):
    return change((FOLDER / "Savings.hence").read_text())


def second(lines=LINES, head="upgrade from Savings", change=lambda s: s):
    before, _, rest = change((FOLDER / "SavingsV2.hence").read_text()).replace("Savings.hence", "First.hence").partition(
        "  upgrade from Savings {\n")
    rows = "".join(f"    {x} = {t}\n" for x, t in lines.items())
    return f"{before}  {head} {{\n{rows}  }}\n{rest.partition('  }' + chr(10))[2]}"


def without(x):
    return {k: t for k, t in LINES.items() if k != x}


def phases(enum="Open, Closed", coins="A, B", lines="phase = old.phase held = old.held"):
    return f"""import "First.hence"
contract New {{
  upgrade from Old {{ {lines} }}
  enum Phase {{ {enum} }}
  enum Coin {{ {coins} }}
  state phase: Phase
  state held: UInt[Coin]
}}
"""


FINE = lambda s: s.replace("bonus() = basisPoints / 100", "bonus() = basisPoints")
SAME, HOLDS, VALUE = "gives the same answer", "an invariant of the new version holds", "gives basisPoints a value"
# Second version, what goes wrong in an example, and what the prover cannot prove. None: nothing.
MEANT = [
    (second(), None, None),
    (second(head="upgrade from Savings except (bonus)", change=FINE), None, None),
    (second(change=FINE), "bonus() changes", "bonus() " + SAME),
    (second({**LINES, "basisPoints": "1000 * old.percent"}), "breaks", HOLDS),
    (second({**LINES, "basisPoints": "10 * old.percent"}), "bonus() changes", "bonus() " + SAME),
    (second({**LINES, "supply": "old.percent", "basisPoints": "old.total"}), "breaks", HOLDS),
    (second({**LINES, "Member.points": "0"}), "breaks the sum", HOLDS),
    (second({**LINES, "admin": "zero"}), "owner() changes", "owner() " + SAME),
    (second({**LINES, "basisPoints": "100 * old.percent / old.percent"}), "undefined div", VALUE),
    (second({**LINES, "basisPoints": "100 * old.percent - 1"}), "undefined sub", VALUE),
]
# First version, second version, and a part of the message. The second one may be wrong or the first.
REJECTED = [
    (first(), second(without("successor")), "the upgrade does not say what successor starts with"),
    (first(), second(without("Member.points")), "the upgrade does not say what Member.points starts with"),
    (first(), second({**LINES, "reserve": "0"}), "unknown field reserve"),
    (first(), second({**LINES, "admin": "old.total"}), "expected address"),
    (first(), second({**LINES, "supply": "old.manager"}), "expected"),
    (first(), second({**LINES, "supply": "old.supply"}), "unknown name old.supply"),
    (first(), second({**LINES, "supply": "total"}), "unknown name total"),
    (first(), second({**LINES, "basisPoints": "supply"}), "unknown name supply"),
    (first(), second({**LINES, "Member.points": "2 * old.Member.points"}), "it starts with a whole field old.x or with 0"),
    (first(), second({**LINES, "Member.points": "1"}), "it starts with a whole field old.x or with 0"),
    (first(), second({**LINES, "Member.points": "old.Member.score"}), "Savings has no field Member.score"),
    (first(), second({**LINES, "Member.points": "old.total"}), "total has another type in Savings"),
    (first(), second({**LINES, "admin": "msg.sender"}), "an upgrade depends only on the fields of the contract, and caller is not one of them"),
    (first(), second({**LINES, "basisPoints": "now"}), "and now is not one of them"),
    (first(), second({**LINES, "supply": "old.total supply = 0"}), "line of the upgrade for supply is declared twice"),
    (first(), second({**LINES, "supply": "?"}), "a search with ? cannot stand inside of an expression"),
    (first(), second({**LINES, "require old.total": "0"}), "expected"),
    (first(), second(head="upgrade from Savings except (rate)"), "rate is not a view of both versions"),
    (first(), second(head="upgrade from Savings except (grant)"), "grant is not a view of both versions"),
    (first(), second(head="upgrade from Purse"), "unknown contract Purse"),
    (first(), second(head="upgrade from SavingsV2"), "SavingsV2 cannot be its own old version"),
    (first().replace("  upgradeable by manager\n", ""), second(), "Savings does not say who may upgrade it"),
    (first(lambda s: s.replace("state total", "upgradeable by zero state total")), None, "second upgradeable"),
    (first().replace("upgradeable by manager", "upgradeable by msg.sender"), None, "who may upgrade depends only on the fields of the contract, and caller is not one of them"),
    (first().replace("upgradeable by manager", "upgradeable by total"), None, "expected address"),
    (first().replace("upgradeable by manager", "upgradeable by manager external upgradeTo(x: address) { }"), None,
     "upgradeTo(address) is declared twice"),
    (first().replace("upgradeable by manager", "upgradeable by manager abi { setCode(address, uint256) = upgrade }"), None,
     "the method that upgrades takes one address and returns nothing"),
    (first().replace("upgradeable by manager", "abi { setCode(address) = upgrade }"), None, "nothing says who may upgrade Savings"),
    (PHASES, phases("Closed, Open"), "Phase has to begin with the members it has in Old"),
    (PHASES, phases("Open"), "Phase has to begin with the members it has in Old"),
    (PHASES, phases(coins="A, B, C"), "held has another type in Old than held has here"),
]

BOOK = """contract Book {
  upgradeable by keeper
  interface Feed { view price(): UInt }
  endpoint Source using Feed
  state keeper: address
  state feed: Source
  state seen: UInt
  entity Account(owner: address) {
    gold: UInt
    silver: UInt
  }
  relation agreed(address, address): UInt
  constructor() { keeper = caller }
  external agree(to: address, n: UInt) { agreed(caller, to) = n }
  external put(g: UInt, s: UInt) {
    Account(caller).gold = g
    Account(caller).silver = s
  }
}
"""


def next_book(line, *fields, head="upgrade from Book", body=""):
    return ('import "First.hence"\ncontract NextBook {\n  interface Feed { view price(): UInt }\n  endpoint Source using Feed\n'
            f"  {head} {{\n    {line}\n  }}\n" + "".join(f"  {x}\n" for x in fields) + body + "}\n")


# First version, second version, and a part of the reason. These sources are correct. The first one is supported.
UNSUPPORTED = [
    (BOOK, next_book("Account.gold = old.Account.gold\n    Account.silver = old.Account.silver\n    holder = 0",
                     "entity Account(owner: address) {\n    gold: UInt\n    silver: UInt\n  }", "relation holder(address): address"),
     "supported"),
    (BOOK, next_book("owner = old.keeper", "state owner: address", head="upgradeable by owner upgrade from Book"),
     "there are at most two versions"),
    (BOOK, next_book("Account.gold = old.Account.gold", "entity Account(owner: address) { gold: UInt }"),
     "dropping Account.silver yet while other fields of the same entries stay"),
    (BOOK, next_book("holder = 0", "relation holder(uint256): address"), "uint256 is longer"),
    (BOOK, next_book("feed = old.feed\n    seen = old.seen", "state feed: Source", "state seen: UInt",
                     body="  external ask() { seen = call feed.price() }\n"), "calls others or needs a loop"),
    (BOOK.replace("  constructor", "  external ask() { seen = call feed.price() }\n  constructor"), None, "calls others or needs a loop"),
]


def reason(one, two):
    """Why the compiler does not support a source."""
    from backend.core import codegen, ir, upgrade
    try:
        was = None
        if two:
            program, places = upgrade.lower(json.loads(specification(one, "--version")), None)
            was = json.loads(json.dumps(codegen.compile(program, codegen.Options(packing=False), places=places, library={}).hints))
        upgrade.lower(json.loads(specification(two or one, "--version")), was)
    except ir.IRError as exc:
        return str(exc)
    return "supported"


def run(*args):
    return subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *map(str, args)], cwd=ROOT,
                          capture_output=True, text=True)


def views(world, address, spec):
    """Every view that has no argument or one account."""
    out = {}
    for m in spec["methods"]:
        if m["view"]:
            for args in [()] if not m["inputs"] else [(a,) for a in range(5)]:
                out[m["signature"], args] = world.call(9, address, m["signature"], *args)
    return out


def wrong(old, new, seed):
    """Upgrades in every state of a random history. The first thing that goes wrong."""
    r = random.Random(seed)
    w = World()
    a = w.deploy(old, 1, r.choice([0, 1, 7, 100]))
    for _ in range(12):
        copied = copy.deepcopy(w)
        before = views(copied, a, old)
        try:
            copied.upgrade(1, a, new)
        except Stuck as e:
            return str(e)
        same = {m["signature"] for m in new["methods"] if m["view"]} - set(new["upgrade"]["except"])
        after = views(copied, a, {"methods": [m for m in new["methods"] if m["signature"] in {k for k, _ in before}]})
        for (name, args), x in before.items():
            if name in same and after[name, args] != x:
                return f"{name} changes"
        try:
            w.call(*r.choice([(1, a, "grant", r.randrange(5), r.randrange(100)), (r.randrange(5), a, "spend", r.randrange(50))]))
        except Revert:
            pass
    return None


def proofs(files):
    """What the prover leaves open for each second version."""
    out = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Upgrades.lean"
        path.write_text("import Hence.Core.Exec.Succeed\nnamespace Hence.Core\n" + "".join(
            f"def source{k} : String := {quote(joined(file))}\ncore_version v{k} := source{k}\ncore_upgrade sound{k} := v{k}\n"
            for k, file in enumerate(files)) + "end Hence.Core\n")
        found = subprocess.run(["lake", "env", "lean", "--json", str(path)], cwd=ROOT, capture_output=True, text=True)
    rows = [json.loads(x) for x in found.stdout.splitlines()]
    for k in range(len(files)):
        # Three lines for each file, behind the first two.
        mine = [r for r in rows if (r["pos"]["line"] - 3) // 3 == k]
        proved = any(r["data"] == "hence-upgrade proved" for r in mine)
        out.append(None if proved else [r["data"] for r in mine if r["severity"] == "error"] or [found.stderr])
    return out


def main():
    core_solvers.find()
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        def pair(k, one, two):
            folder = Path(tmp) / str(k)
            folder.mkdir()
            (folder / "First.hence").write_text(one)
            (folder / "Second.hence").write_text(two or 'import "First.hence"\n')
            return folder / ("Second.hence" if two else "First.hence")
        old_file = pair("old", first(), None)
        old = load_version(old_file)
        for k, (text, expected, _) in enumerate(MEANT):
            new = load_version(pair(f"meant{k}", first(), text))
            got = [x for x in (wrong(old, new, seed) for seed in range(12)) if x]
            # Which fault comes first depends on the history.
            if got if expected is None else not any(expected in x for x in got):
                failures.append(f"upgrade {k}\n    expected: {expected}\n    got: {got}")
        # Only the manager may upgrade, and the second version does not allow another upgrade.
        w = World()
        a, new = w.deploy(old, 1, 7), load_version(pair("good", first(), second()))
        for sender, allowed in ((2, False), (1, True), (1, False)):
            try:
                w.upgrade(sender, a, new)
                done = True
            except Revert:
                done = False
            if done != allowed:
                failures.append(f"upgrade by {sender}: {done}")
        # The report names what is lost and the method that upgrades.
        lost = load_version(pair("lost", PHASES, phases("Open, Closed, Paused")))
        if lost["upgrade"]["dropped"] != ["keeper", "seen"]:
            failures.append(f"dropped: {lost['upgrade']['dropped']}")
        renamed = load_version(pair("renamed", first().replace(
            "upgradeable by manager", "upgradeable by manager abi { setImplementation(address) = upgrade }"), None))
        names = [x["upgradeable"] and x["upgradeable"]["method"] for x in (old, renamed, new)]
        if names != ["upgradeTo(address)", "setImplementation(address)", None]:
            failures.append(f"methods: {names}")
        files = [pair(f"rejected{k}", one, two) for k, (one, two, _) in enumerate(REJECTED)]
        rows = [json.loads(x) for x in run("--version", "--json", *files).stdout.splitlines()]
        for (_, two, expected), file, row in zip(REJECTED, files, rows, strict=True):
            if row.get("ok", True) or expected not in row["message"]:
                failures.append(f"{file.parent.name}\n    expected: {expected}\n    got: {row.get('message', 'accepted')}")
        for k, (one, two, expected) in enumerate(UNSUPPORTED):
            file = pair(f"unsupported{k}", one, two)
            got = reason(file.with_name("First.hence"), file if two else None)
            if expected not in got or (expected == "supported") != (got == "supported"):
                failures.append(f"{file.parent.name}\n    expected: {expected}\n    got: {got}")
        told = proofs([Path(tmp) / f"meant{k}" / "Second.hence" for k in range(len(MEANT))])
        for k, ((_, _, expected), got) in enumerate(zip(MEANT, told, strict=True)):
            if (got is not None) if expected is None else (got is None or not any(expected in x for x in got)):
                failures.append(f"proof {k}\n    expected: {expected}\n    got: {got}")
    for x in failures:
        print("FAIL", x)
    print(f"{len(MEANT)} upgrades on reachable states, {len(REJECTED)} rejected sources, "
          f"{len(UNSUPPORTED)-1} unsupported ones, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
