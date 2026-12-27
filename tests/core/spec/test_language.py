"""The grammar in docs/reference/hence.ebnf against the parser, in both directions.

Random texts of the grammar have to be accepted by the parser. All sources of this repository, and all of these texts
with one or two words left out, added, exchanged or replaced, have to get the same answer from both. Every branch of
the grammar has to occur in the random texts and in a source of the repository. In the repository only sources count that mean
something, so each branch has a valid example. The rules for words are compared on random characters.
A page that quotes a rule in a block with the name `ebnf` has to quote it word for word.
What the grammar allows can still have an unknown name or read a field after its change. So the reader also gets each source as it is, and
may refuse only those in REFUSED.

    test_language.py [--count N] [--seed N]"""
import argparse, random, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[2] / "untrusted")]
import language
from language import MARKS, NAMES, RESERVED, ROOT, SYNTAX, accepts, branches, parts, show, text, words
from test_grammar import ask
import core_quick

# Keep the mapping from a seed to test inputs independent of Python's hash seed.
REPLACEMENTS = [*sorted(MARKS), *sorted(RESERVED), *NAMES, "7"]
CHARACTERS = ["a", "x", "0", "9", "_", '"', "/", "//", "\n", " ", "\t", "\r\n", "let", "0x", "sum", "é", "~", "$", "&", "|", *sorted(MARKS)]


# The sources that the reader has to refuse, with a part of its reason. Those of tests/core/unseen are kept as their authors wrote them.
REFUSED = {
    "bench/results/inventory/Four.hence": "expected ,",
    "examples/core/properties/Allocation.hence": "a property needs a file of its own",
    "examples/core/properties/ShareLedger.hence": "a property needs a file of its own",
    "examples/core/tokens/ERC20.hence": "expected a contract",
    "examples/core/tokens/FixedToken.hence": "unknown name supply",
    "examples/theorems/ERC20.hence": "expected a contract",
    "tests/core/small/OpenNobody.hence": "there is no external method tick",
    "tests/core/spec/forms/Claims.hence": "a property needs a file of its own",
    "tests/core/unseen/DeadlineEscrow.hence": "has already changed count",
    "tests/core/unseen/MultiSig.hence": "Payment is a whole record",
    "tests/core/unseen/Raffle.hence": "unknown function hash",
}


def misread():
    """The sources that the reader refuses by mistake, and those that it should refuse."""
    names = subprocess.run(["git", "ls-files", "*.hence"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    for path, got in core_quick.read([ROOT / x for x in names]).items():
        name, why = str(path.relative_to(ROOT)), "" if isinstance(got, dict) else str(got)
        if why and name not in REFUSED:
            yield f"{name}: the reader refuses it: {why[:200]}"
        elif REFUSED.get(name, "") not in why:
            yield f"{name}: the reader has to refuse it, since {REFUSED[name]}, but it says {why[:200] or 'yes'}"


def sources():
    """All Hence files without their imports, which are not a matter of the parser."""
    listed = subprocess.run(["git", "ls-files", "*.hence"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\n")
    for name in filter(None, listed):
        yield name, "\n".join("" if x.startswith("import ") else x for x in (ROOT / name).read_text().split("\n"))


def misquoted():
    """The rules in the pages that differ from the grammar."""
    def rules(s):
        s, rule = re.sub(r"//.*", "", s), re.compile(r"^(\w+)\s*= (.*?) \.\s*?$", re.S | re.M)
        return {"the text between its rules": rest} if (rest := rule.sub("", s).strip()) else {m[1]: " ".join(m[2].split()) for m in rule.finditer(s)}
    whole = rules(language.FILE.read_text())
    assert set(whole) == set(language.RULES)
    for page in sorted((ROOT / "docs").rglob("*.md")):
        for block in re.findall(r"^```ebnf\n(.*?)^```", page.read_text(), re.S | re.M):
            yield from (f"{page.relative_to(ROOT)} quotes {x} in other words than the grammar" for x, r in rules(block).items() if whole.get(x) != r)


def without_imports(xs):
    while xs[:1] == ["import"]:
        xs = xs[2:]
    return xs


def changed(rng, xs):
    """The words with one or two small mistakes."""
    xs = list(xs)
    for _ in range(rng.choice([1, 1, 1, 2])):
        if not xs:
            break
        k = rng.randrange(len(xs))
        kind = rng.randrange(5)
        if kind == 0:
            del xs[k]
        elif kind == 1:
            xs.insert(k, rng.choice([*xs, *REPLACEMENTS, "0x", "3x", '"s"']))
        elif kind == 2:
            xs[k] = rng.choice([*xs, *REPLACEMENTS, '"s"'])
        elif kind == 3 and k + 1 < len(xs):
            xs[k], xs[k + 1] = xs[k + 1], xs[k]
        else:
            j = min(len(xs), k + rng.randint(1, 6))
            xs[k:k] = xs[k:j]
    return xs


def smallest(source):
    """A short part of a text about which grammar and parser disagree."""
    xs, step = [w for _, w in words(source) or []], 64
    while xs and step:
        shorter = [xs[:k] + xs[k + step:] for k in range(0, len(xs), step)]
        answers = ask([{"file": " ".join(ys)} for ys in shorter])
        for ys, got in zip(shorter, answers):
            if accepts(words(" ".join(ys))) != (got is None):
                xs = ys
                break
        else:
            step //= 2
    return " ".join(xs) or source


def check(count=3000, seed=1):
    rng = random.Random(seed)
    failures = [*misquoted(), *misread()]
    named = {x[1] for r in SYNTAX.values() for x in parts(r) if x[0] == "ref"}
    failures += [f"nothing uses the rule {x}" for x in SYNTAX if x not in named and x != "File"]
    failures += [f"there is no rule {x}" for x in named - set(language.RULES)]
    quoted = {x[1] for r in SYNTAX.values() for x in parts(r) if x[0] == "text"}
    failures += [f"{x} is reserved, but no rule has it" for x in RESERVED - quoted]
    failures += [f"{x} is no mark" for x in quoted if not x[0].isalpha() and x not in MARKS]

    questions, expected = [], []

    def compare(what, source, used=None):
        got = words(source)
        questions.append({"file": source})
        expected.append((what, got is not None and accepts(got, used=used)))
        return got

    seen = set()
    rare, made = [id(x) for _, x in branches()], 0
    while made < count or made < 10 * count and any(x not in seen for x in rare):       # a rare branch can take longer
        made += 1
        xs = without_imports(text(rng, size=rng.choice([15, 40, 120, 250]), seen=seen))
        compare("a text of the grammar", " ".join(xs))
        compare("a changed text", " ".join(changed(rng, xs)))
    # Where one part follows another without a mark between them, a random text can break one of the two rules about ends.
    broken = sum(not good for _, good in expected[::2])
    if broken > made // 20:
        failures.append(f"{broken} of {made} random texts do not belong to the grammar")
    failures += [f"no random text has {show(x)} of {name}" for name, x in branches() if id(x) not in seen]
    # Both ABI alias positions admit keywords, except for the constructor.
    for alias in [*sorted(RESERVED), "constructorX"]:
        for item in (f"view {alias} = 0", f"f as {alias}()"):
            tokens = compare("ABI alias", "contract C { abi { " + item + " } }")
            if accepts(tokens) != (alias != "constructor"):
                failures.append(f"unexpected ABI name rule for {item}")
    used, files = set(), 0
    found = list(sources())
    for (name, source), wrong in zip(found, ask([{"path": str(ROOT / name)} for name, _ in found])):
        files += 1
        got = compare(name, source, None if wrong else used)
        if got:
            compare(f"{name} with a mistake", " ".join(changed(rng, [w for _, w in got])))
    failures += [f"no source of this repository has {show(x)} of {name}" for name, x in branches() if id(x) not in used and x != ("many", ("ref", "Import"))]
    for _ in range(count):
        s = "".join(rng.choice(CHARACTERS) for _ in range(rng.randint(1, 12)))
        compare("random characters", f"contract C {{ const a = {s}\n}}")
        got = words(s)
        questions.append({"words": s})
        expected.append(("the words of a text", got and [w for _, w in got]))

    good = shown = 0
    for q, (what, want), got in zip(questions, expected, ask(questions)):
        if "words" in q:
            # The parser reads a mark of any character and a number with a letter in it, and refuses them later.
            if want is not None and got != want:
                failures.append(f"{q['words']!r}\n    the grammar reads {want}, the parser {got}")
            continue
        good += got is None
        if want != (got is None):
            shown += 1
            text_ = smallest(q["file"]) if shown < 5 else q["file"]
            failures.append(f"{what}: the grammar {'accepts' if want else 'refuses'} it, the parser says {got or 'yes'}\n    {text_[:600]!r}")
    return count, files, good, len(questions) - count - good, failures


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--count", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    count, files, good, bad, failures = check(args.count, args.seed)
    for f in failures[:25]:
        print("FAIL", f)
    print(f"{len(SYNTAX)} rules, {count} random texts, {files} sources, and all of them with a mistake: {good} accepted and {bad} refused by both, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
