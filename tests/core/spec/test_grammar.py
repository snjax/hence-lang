"""Random expressions against the table "Order of operators" in docs/core-language.md.

The printer below follows that table and does not look at the parser. It writes a random expression with the
fewest parentheses, and the parser has to read the same expression. Without any one pair of them it has to read
something else or refuse the text, otherwise the parentheses were not needed. The reading of an expression, which
has all parentheses, must be the same expression, and a report shows it if the source has fewer. The last part takes
the words in which a report shows an invariant: as a source they must mean the same invariant.

    test_grammar.py [--count N] [--seed N]"""
import argparse, json, random, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent

# The rows of the table, the weakest one first. An `if` is weaker than all of them.
ROWS = [["||"], ["&&"], ["==", "!=", "<", "<=", ">", ">="], ["+", "-"], ["*", "/", "%"], ["^"]]
ROW = {op: k for k, ops in enumerate(ROWS, 1) for op in ops}
CHAIN, POWER, NOT, POSTFIX = ROW["=="], ROW["^"], len(ROWS) + 1, len(ROWS) + 2
# Some of them are words of the language in other places.
NAMES = ["a", "b", "x1", "total", "value", "from", "to", "pay", "of", "min", "max", "caller", "self", "sum"]


class Open(str):
    """A parenthesis that only groups."""


class Close(Open):
    pass


def group(words):
    return [Open("("), *words, Close(")")]


def row(xs):
    out = []
    for x in xs:
        out += [",", *write(x)] if out else write(x)
    return out


def write(t, row_=0, last=True):
    """The words of a term. It stands where operators below `row_` need parentheses. `last` says that
    nothing follows before the end of the brackets around it."""
    kind = t[0]
    if kind in ("num", "name"):
        return [str(t[1])]
    if kind == "field":
        return [*write(t[1], POSTFIX, False), ".", t[2]]
    if kind == "at":
        return [*write(t[1], POSTFIX, False), "[", *write(t[2]), "]"]
    if kind == "app":
        return [t[1], "(", *row(t[2]), ")"]
    if kind == "vector":
        return ["[", *row(t[1]), "]"]
    if kind == "over":
        return [t[1], t[2], "in", t[3], "{", *write(t[4]), "}"]
    if kind == "if":
        # Everything after `else` belongs to it, so it can stand open only at the end.
        out = ["if", *write(t[1]), "then", *write(t[2]), "else", *write(t[3])]
        return out if last else group(out)
    if kind == "not":
        if NOT < row_:
            return group(write(t))
        return ["!", *write(t[1], NOT, last)]
    _, op, x, y = t
    k = ROW[op]
    if k < row_:
        return group(write(t))
    left, right = (k + 1, k + 1) if k == CHAIN else (k + 1, k) if k == POWER else (k, k + 1)
    return [*write(x, left, False), op, *write(y, right, last)]


def spaced(rng, words):
    """Any space between two words, and none where none is needed."""
    out = ""
    for w in words:
        need = out and (out[-1].isalnum() or out[-1] == "_") and (w[0].isalnum() or w[0] == "_")
        gap = rng.choice([" ", " ", "", "", "\n", "  ", " // a comment ) || (\n"])
        out += (gap or " " if need else gap) + w
    return out


def tree(rng, size):
    """Any term, whatever its type is."""
    if size <= 1:
        return ["num", rng.choice([0, 1, 7, 10**18])] if rng.random() < .3 else ["name", rng.choice(NAMES)]
    kind = rng.choices(["bin", "not", "if", "at", "field", "app", "vector", "over"], [60, 12, 12, 5, 5, 4, 2, 3])[0]
    part = lambda: tree(rng, rng.randint(1, size - 1))
    if kind == "bin":
        k = rng.randint(1, size - 1)
        return ["bin", rng.choice(rng.choice(ROWS)), tree(rng, k), tree(rng, size - k)]
    if kind == "not":
        return ["not", tree(rng, size - 1)]
    if kind == "if":
        return ["if", tree(rng, max(1, size // 3)), tree(rng, max(1, size // 3)), tree(rng, max(1, size // 3))]
    if kind == "at":
        return ["at", part(), part()]
    if kind == "field":
        return ["field", part(), rng.choice(["x", "balance", "from"])]
    if kind == "app":
        return ["app", rng.choice(["f", "Buyer", "value", "to", "sum"]), [part() for _ in range(rng.randint(0, 3))]]
    if kind == "vector":
        return ["vector", [part() for _ in range(rng.randint(1, 3))]]
    return ["over", rng.choice(["each", "sum", "product"]), "k", "Side", tree(rng, size - 1)]


BEFORE = """contract C { enum E { u, v } state a, b, c: UInt state p, q: bool state h: address state w: UInt[E]
  relation f(address): UInt entity U(o: address) { x: UInt }"""
LIMITS = [1, 2, 3, 7, 10**6, 10**18, 2**64, 2**64 - 1, 2**128, 2**256 - 1]


def number(rng, size):
    if size <= 1:
        return rng.choice([["name", "a"], ["name", "b"], ["name", "c"], ["num", rng.choice(LIMITS)], ["at", ["name", "w"], ["name", "u"]],
                           ["app", "f", [["name", "h"]]], ["field", ["app", "U", [["name", "h"]]], "x"]])
    k = rng.randint(1, size - 1)
    if rng.random() < .15:
        return ["if", condition(rng, k), number(rng, size - k), number(rng, size - k)]
    if rng.random() < .15:
        return ["bin", "^", number(rng, size - 1) if rng.random() < .7 else ["name", "a"], rng.choice([["num", 2], ["num", 3], ["name", "b"]])]
    return ["bin", rng.choice("+-*/%"), number(rng, k), number(rng, size - k)]


def condition(rng, size):
    if size <= 1:
        return ["name", rng.choice("pq")]
    k = rng.randint(1, size - 1)
    kind = rng.choices(["compare", "and", "not", "same", "if"], [50, 25, 10, 10, 5])[0]
    if kind == "compare":
        return ["bin", rng.choice(ROWS[CHAIN - 1]), number(rng, k), number(rng, size - k)]
    if kind == "and":
        return ["bin", rng.choice(["&&", "||"]), condition(rng, k), condition(rng, size - k)]
    if kind == "not":
        return ["not", condition(rng, size - 1)]
    if kind == "same":
        return ["bin", rng.choice(["==", "!="]), condition(rng, k), condition(rng, size - k)]
    return ["if", condition(rng, k), condition(rng, size - k), condition(rng, size - k)]


def ask(rows):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "questions"
        path.write_text("".join(json.dumps(r) + "\n" for r in rows))
        got = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "grammar.lean"), str(path)],
                             cwd=ROOT, capture_output=True, text=True)
    answers = got.stdout.splitlines()
    if got.returncode or len(answers) != len(rows):
        sys.exit(f"grammar.lean gave {len(answers)} answers to {len(rows)} questions\n{got.stdout[-1500:]}{got.stderr[-1500:]}")
    return [json.loads(x) for x in answers]


def check(count=2000, seed=1):
    """The number of expressions, of pairs of parentheses that were left out, and of claims, with all failures."""
    rng = random.Random(seed)
    questions, expected = [], []
    pairs = claims = 0
    for _ in range(count):
        t = tree(rng, rng.randint(1, 14))
        words = write(t)
        questions.append({"tree": spaced(rng, words)})
        expected.append(("reads", t))
        questions.append({"reading": spaced(rng, words)})
        expected.append(("fully", t))
        opened = [k for k, w in enumerate(words) if type(w) is Open]
        if opened:
            first = rng.choice(opened)
            depth = 0
            for second in range(first, len(words)):
                depth += (type(words[second]) is Open) - (type(words[second]) is Close)
                if not depth:
                    break
            questions.append({"tree": spaced(rng, words[:first] + words[first + 1:second] + words[second + 1:])})
            expected.append(("differs", t))
            pairs += 1
    for _ in range(count // 2):
        shape = rng.random()
        if shape < .85:
            words = write(condition(rng, rng.randint(2, 9)))
        else:
            words = ["sum", "(", "U", ".", "x", ")", "=", *write(number(rng, rng.randint(1, 5)))]
        questions.append({"claim": spaced(rng, words), "before": BEFORE})
        expected.append(("shows", None))
    failures = []
    for question, (what, t), answer in zip(questions, expected, ask(questions)):
        if what == "reads" and answer != t:
            failures.append(f"{question['tree']!r}\n    expected: {json.dumps(t)}\n    read as:  {json.dumps(answer)}")
        elif what == "differs" and answer == t:
            failures.append(f"{question['tree']!r}\n    is read like the text with one more pair of parentheses")
        elif what == "fully" and (not answer or answer["tree"] != t):
            failures.append(f"{question['reading']!r}\n    its reading means something else: {json.dumps(answer)}")
        elif what == "fully" and answer["complete"] != (answer["text"].count("(") == "".join(write(t)).count("(")):
            failures.append(f"{question['reading']!r}\n    complete: {answer['complete']}, but the reading is {answer['text']!r}")
        elif what == "shows" and "claims" in answer:
            claims += 1
            failures += [f"{question['claim']!r}\n    a report shows it as {c['text']!r}, which means something else"
                         for c in answer["claims"] if not c["same"]]
    if claims < count // 4:
        failures.append(f"only {claims} of {count // 2} claims are valid")
    return count, pairs, claims, failures


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--count", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    count, pairs, claims, failures = check(args.count, args.seed)
    for f in failures[:20]:
        print("FAIL", f)
    print(f"{count} expressions, {pairs} without a pair of parentheses, {claims} claims as a report shows them, {len(failures)} failures")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
