"""The grammar in docs/reference/hence.ebnf as a program: it writes random texts of the language and decides whether
a text belongs to it. The parser is not used here, see test_language.py for the comparison."""
import re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
FILE = ROOT / "docs/reference/hence.ebnf"
# What stands in the file after // is for readers, also the two rules where a part ends. This is the second one.
FREE, NAMED = {"value", "from", "to", "of", "pay", "with", "gas"}, {"[", ".", "=", "+=", "-="}
sys.setrecursionlimit(20000)

# ### Reading the file. A rule becomes a nested tuple:
#   ("text", x)  ("ref", name)  ("range", a, b)  ("or", *xs)  ("all", *xs)  ("maybe", x)  ("many", x)  ("but", x, y)

SYMBOL = re.compile(r'\s+|//[^\n]*|("[^"\n]*"|`[^`\n]*`)|([A-Za-z]+)|([=.|()\[\]{}…-])')


def rules(text):
    symbols, at = [], 0
    while at < len(text):
        m = SYMBOL.match(text, at)
        if not m:
            sys.exit(f"{FILE.name}, line {text.count(chr(10), 0, at) + 1}: {text[at:at + 20]!r} is no symbol of a grammar")
        at = m.end()
        if m[1] or m[2] or m[3]:
            symbols.append(("text", m[1][1:-1]) if m[1] else ("ref", m[2]) if m[2] else m[3])
    symbols.reverse()

    def take(x):
        got = symbols.pop()
        assert got == x, f"expected {x}, found {got}"

    def either():
        xs = [difference()]
        while symbols[-1] == "|":
            symbols.pop()
            xs.append(difference())
        return xs[0] if len(xs) == 1 else ("or", *xs)

    def difference():
        x = row()
        if symbols[-1] == "-":
            symbols.pop()
            return ("but", x, row())
        return x

    def row():
        xs = []
        while isinstance(symbols[-1], tuple) or symbols[-1] in "([{":
            s = symbols.pop()
            if isinstance(s, tuple):
                if symbols[-1] == "…":
                    symbols.pop()
                    s = ("range", s[1], symbols.pop()[1])
                xs.append(s)
            else:
                x = either()
                take({"(": ")", "[": "]", "{": "}"}[s])
                xs.append(x if s == "(" else ("maybe" if s == "[" else "many", x))
        return xs[0] if len(xs) == 1 else ("all", *xs)

    out = {}
    while symbols:
        name = symbols.pop()[1]
        assert name not in out, f"{name} has two rules"
        take("=")
        out[name] = either()
        take(".")
    return out


RULES = rules(FILE.read_text())
SYNTAX = {x: r for x, r in RULES.items() if x[0].isupper()}
RESERVED = {x[1] for x in RULES["reserved"][1:]}
MARKS = {x[1] for x in RULES["mark"][1:]}


def parts(r):
    """The rule and everything inside of it."""
    yield r
    for x in r[1:]:
        if isinstance(x, tuple):
            yield from parts(x)


# ### Words

def pattern(r):
    kind = r[0]
    if kind == "text":
        return re.escape(r[1])
    if kind == "ref":
        return pattern(RULES[r[1]])
    if kind == "range":
        return f"[{re.escape(r[1])}-{re.escape(r[2])}]"
    if kind == "but":
        return f"(?:(?!(?:{pattern(r[2])}){'(?![A-Za-z0-9_])' if r[2] == ('ref', 'reserved') else ''}){pattern(r[1])})"
    if kind == "all":
        return "".join(map(pattern, r[1:]))
    inner = "|".join(sorted(map(pattern, r[1:]), key=len, reverse=True))
    return f"(?:{inner})" + {"or": "", "maybe": "?", "many": "*"}[kind]


WORD = re.compile("|".join(f"(?P<{x}>{pattern(RULES[x])}){'(?![A-Za-z0-9_])' if x in ('reserved', 'number') else ''}" for x in ("reserved", "name", "number", "string", "mark")))
SPACE = re.compile(r"(?:[ \t\r\n]|//[^\n]*)*")


def words(text):
    """A list of (kind, word), or None."""
    out, at = [], SPACE.match(text).end()
    while at < len(text):
        m = WORD.match(text, at)
        if not m:
            return None
        out.append((m.lastgroup, m[0]))
        at = SPACE.match(text, m.end()).end()
    return out


# ### Deciding whether a text belongs to a rule

def starts(r, seen=()):
    """The words with which the rule can begin, as texts and as kinds of words. None is the empty text."""
    kind = r[0]
    if kind == "text":
        return {r[1]}
    if kind == "ref":
        return starts(SYNTAX[r[1]]) if r[1] in SYNTAX else {("kind", r[1])}
    if kind == "but":
        return starts(r[1])
    if kind in ("maybe", "many"):
        return starts(r[1]) | {None}
    if kind == "or":
        return set().union(*map(starts, r[1:]))
    out = {None}
    for x in r[1:]:
        out = out - {None} | starts(x)
        if None not in out:
            break
    return out


BEGIN = {}


def begins(r):
    if id(r) not in BEGIN:
        BEGIN[id(r)] = starts(r)
    return BEGIN[id(r)]


def accepts(tokens, rule=("ref", "File"), used=None):
    """Whether the words are a text of this rule. `used` receives every branch of the grammar on the way."""
    memo = {}

    def keyword(k, x):
        return tokens[k][1] == x and tokens[k][0] != "string" and not (x in FREE and k + 1 < len(tokens) and tokens[k + 1][1] in NAMED)

    def possible(r, k):
        first = begins(r)
        return None in first or k < len(tokens) and (tokens[k][1] in first and tokens[k][0] != "string" or ("kind", tokens[k][0]) in first)

    def ends(r, k):
        """All places where a text of the rule that begins at `k` can end."""
        kind = r[0]
        if kind == "text":
            return {k + 1} if k < len(tokens) and keyword(k, r[1]) else set()
        if not possible(r, k):
            return set()
        if kind == "ref":
            if r[1] not in SYNTAX:
                return {k + 1} if k < len(tokens) and tokens[k][0] == r[1] else set()
            if (r[1], k) not in memo:
                out = ends(SYNTAX[r[1]], k)
                if r[1] in ("Primary", "Place", "Rule"):
                    # The first rule about ends.
                    out = {e for e in out if e == len(tokens) or tokens[e][1] != "[" and not (tokens[e][1] == "(" and tokens[e - 1][0] == "name")}
                memo[r[1], k] = out
            return memo[r[1], k]
        if kind == "but":
            return ends(r[1], k) - ends(r[2], k)
        if kind == "or":
            return set().union(*(ends(x, k) for x in r[1:]))
        if kind == "maybe":
            # The second rule: such a word goes on with the call before it.
            first = r[1][1] if r[1][0] == "all" else r[1]
            held = first[0] == "text" and first[1] in FREE and k < len(tokens) and keyword(k, first[1])
            return ends(r[1], k) if held else {k} | ends(r[1], k)
        if kind == "many":
            out, new = {k}, {k}
            while new:
                new = set().union(*(ends(r[1], j) for j in new)) - out
                out |= new
            return out
        out = {k}
        for x in r[1:]:
            out = set().union(*(ends(x, j) for j in out))
        return out

    good = len(tokens) in ends(rule, 0)
    if good and used is not None:
        trace(ends, rule, 0, len(tokens), used)
    return good


def trace(ends, r, a, b, used):
    """Walk along one derivation of the words from `a` to `b`, and note each branch."""
    todo = [(r, a, b)]
    while todo:
        r, a, b = todo.pop()
        kind = r[0]
        if kind == "ref" and r[1] in SYNTAX:
            todo.append((SYNTAX[r[1]], a, b))
        elif kind == "but":
            todo.append((r[1], a, b))
        elif kind == "or":
            x = next(x for x in r[1:] if b in ends(x, a))
            used.add(id(x))
            todo.append((x, a, b))
        elif kind == "maybe":
            if a != b:
                used.add(id(r))
                todo.append((r[1], a, b))
        elif kind in ("many", "all"):
            # A path from a to b, over one item after the other.
            back, layer = [], {a}
            items = r[1:] if kind == "all" else iter(lambda: r[1], None)
            if kind == "many" and a == b:
                continue
            for x in items:
                step = {}
                for j in layer:
                    for e in ends(x, j):
                        step.setdefault(e, j)
                back.append((x, step))
                layer = set(step) if kind == "all" else set(step) - {j for _, s in back[:-1] for j in s}
                if kind == "many":
                    used.add(id(r))
                    if b in step:
                        break
            for x, step in reversed(back):
                todo.append((x, step[b], b))
                b = step[b]


def branches():
    """Every branch of the grammar that a text can take or leave: the name of the rule and the branch."""
    for name, r in SYNTAX.items():
        for x in () if r[0] == "but" else parts(r):
            if x[0] == "or":
                yield from ((name, y) for y in x[1:])
            elif x[0] in ("maybe", "many"):
                yield name, x


def show(r):
    kind = r[0]
    if kind in ("text", "ref"):
        return f'"{r[1]}"' if kind == "text" else r[1]
    if kind == "or":
        return "( " + " | ".join(map(show, r[1:])) + " )"
    if kind == "all":
        return " ".join(map(show, r[1:]))
    return ("[ %s ]" if kind == "maybe" else "{ %s }") % show(r[1])


# ### Writing a text

def weight(r, known):
    """The number of words of the shortest text."""
    kind = r[0]
    if kind == "ref":
        return known.get(r[1], 1 if r[1] not in SYNTAX else float("inf"))
    if kind == "but":
        return weight(r[1], known)
    if kind in ("maybe", "many"):
        return 0
    if kind == "or":
        return min(weight(x, known) for x in r[1:])
    return 1 if kind == "text" else sum(weight(x, known) for x in r[1:])


SHORTEST = {}
for _ in SYNTAX:
    SHORTEST.update({x: weight(r, SHORTEST) for x, r in SYNTAX.items()})

def inside(r, below={}):
    """All branches that a text of `r` can have, also in other rules."""
    if id(r) not in below:
        found, todo, rules_ = set(), [r], set()
        while todo:
            for x in parts(todo.pop()):
                found.add(id(x))
                if x[0] == "ref" and x[1] in SYNTAX and x[1] not in rules_:
                    rules_.add(x[1])
                    todo.append(SYNTAX[x[1]])
        below[id(r)] = found & {id(x) for _, x in branches()}
    return below[id(r)]


NAMES = ["a", "b", "x1", "Total", "value", "from", "to", "of", "pay", "min", "max", "sum", "uint256", "product", "nondecreasing"]
NUMBERS = ["0", "1", "10000", "0x1F", "0x" + "Ab" * 20]
SAMPLES = {"name": NAMES, "number": NUMBERS, "reserved": sorted(RESERVED), "string": ['""', '"to few"', '"let"']}


def text(rng, rule="File", size=60, seen=None):
    """The words of a random text. Ways to a branch that no text has taken yet are preferred, `seen` has the others."""
    seen = set() if seen is None else seen
    out = []

    def new(r):
        return not inside(r) <= seen

    def go(r, room):
        kind = r[0]
        if kind == "text":
            out.append(r[1])
        elif kind == "ref":
            if r[1] in SYNTAX:
                go(SYNTAX[r[1]], room)
            else:
                out.append(rng.choice(SAMPLES[r[1]]))
        elif kind == "but":
            before = len(out)
            go(r[1], room)
            while accepts(words(" ".join(out[before:])), r[2]):
                del out[before:]
                go(r[1], room)
        elif kind == "or":
            fit = [x for x in r[1:] if weight(x, SHORTEST) <= max(room, 1)] or [min(r[1:], key=lambda x: weight(x, SHORTEST))]
            x = rng.choice([x for x in fit if new(x)] or fit if rng.random() < .5 else fit)
            seen.add(id(x))
            go(x, room)
        elif kind in ("maybe", "many"):
            while weight(r[1], SHORTEST) <= room and rng.random() < (.8 if new(r) else .5):
                seen.add(id(r))
                before = len(out)
                go(r[1], int(room * rng.choice([.3, .6, .9])))
                room -= len(out) - before
                if kind == "maybe":
                    break
        else:
            need = [weight(x, SHORTEST) for x in r[1:]]
            spare = max(0, room - sum(need))
            for x, n in zip(r[1:], need):
                before = len(out)
                # A long part leaves room for those behind it, not always, so that each of them can be long.
                go(x, n + int(spare * rng.choice([.4, 1])))
                spare -= max(0, len(out) - before - n)
    go(("ref", rule), size)
    return out
