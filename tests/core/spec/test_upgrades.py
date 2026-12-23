"""Declarations of upgrades: what they do to states that calls can reach, and which sources are refused.
Nothing proves an upgrade yet. The simulator tries the declared function on examples only."""
import copy, json, random, subprocess, sys, tempfile
from pathlib import Path

from simulate import ROOT, Revert, Stuck, World, load_version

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
    return change((FOLDER / "Savings.hence").read_text()).replace("{", "{\n  upgradeable by manager", 1)


def second(lines=LINES, head="upgrade from Savings", change=lambda s: s):
    rows = "".join(f"    {x} = {t}\n" for x, t in lines.items())
    return 'import "First.hence"\n' + change((FOLDER / "SavingsV2.hence").read_text()).replace(
        "contract SavingsV2 {", f"contract SavingsV2 {{\n  {head} {{\n{rows}  }}", 1)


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
# Second version, and what goes wrong. None: nothing does.
MEANT = [
    (second(), None),
    (second(head="upgrade from Savings except (bonus)", change=FINE), None),
    (second(change=FINE), "bonus() changes"),
    (second({**LINES, "basisPoints": "1000 * old.percent"}), "breaks"),
    (second({**LINES, "basisPoints": "10 * old.percent"}), "bonus() changes"),
    (second({**LINES, "supply": "old.percent", "basisPoints": "old.total"}), "breaks"),
    (second({**LINES, "Member.points": "0"}), "breaks the sum"),
    (second({**LINES, "admin": "zero"}), "owner() changes"),
    (second({**LINES, "basisPoints": "100 * old.percent / old.percent"}), "undefined div"),
    (second({**LINES, "basisPoints": "100 * old.percent - 1"}), "undefined sub"),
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
    (first(), second({**LINES, "admin": "msg.sender"}), "an upgrade cannot depend on the caller or the time"),
    (first(), second({**LINES, "basisPoints": "now"}), "an upgrade cannot depend on the caller or the time"),
    (first(), second({**LINES, "supply": "old.total supply = 0"}), "line of the upgrade for supply is declared twice"),
    (first(), second({**LINES, "supply": "?"}), "expected"),
    (first(), second({**LINES, "require old.total": "0"}), "expected"),
    (first(), second(head="upgrade from Savings except (rate)"), "rate is not a view of both versions"),
    (first(), second(head="upgrade from Savings except (grant)"), "grant is not a view of both versions"),
    (first(), second(head="upgrade from Purse"), "unknown contract Purse"),
    (first(), second(head="upgrade from SavingsV2"), "SavingsV2 cannot be its own old version"),
    ((FOLDER / "Savings.hence").read_text(), second(), "Savings does not say who may upgrade it"),
    (first(lambda s: s.replace("state total", "upgradeable by zero state total")), None, "second upgradeable"),
    (first().replace("upgradeable by manager", "upgradeable by msg.sender"), None, "who may upgrade cannot depend on the caller"),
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
UNCERTIFIED = "contracts with upgrades cannot be certified yet"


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


def main():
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
        for k, (text, expected) in enumerate(MEANT):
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
        # No certificate can be silent about an upgrade.
        claim = Path(tmp) / "old" / "Claim.hence"
        claim.write_text('import "First.hence"\nproperty P of Savings { percent <= 100 }\n')
        for args in (("--check", old_file), ("--check", Path(tmp) / "good" / "Second.hence"), ("--properties", claim)):
            got = run(*args)
            if got.returncode != 1 or UNCERTIFIED not in got.stdout + got.stderr:
                failures.append(f"{args}: {got.stdout + got.stderr}")
    for x in failures:
        print("FAIL", x)
    print(f"{len(MEANT)} upgrades on reachable states, {len(REJECTED)} rejected sources, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
