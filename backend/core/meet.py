"""What holds where the paths of a branch meet, in terms of what was known before the branch.

A conditional yields words whose origin only its arms know. The lowering writes a `note` after it,
which says what the words are. It produces no code. If the paths go on as one from there, the note
becomes the statement that every path owes and that the rest may use, see `hints.cut`.

`$a3` in such a text is the fourth argument of the note, `$l0` a storage word that some arm loads
and that has not changed since before the branch. The first `gives` arguments are the words that the note
defines. The others it only uses.
"""
from functools import reduce

from .ir import Node
from .nat import ONE, ZERO, add, boolean, sub, value

SIGNS = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "pow": "^"}
RELATIONS = {"le": "<=", "lt": "<", "eq": "="}
AMBIENT = {"sender": "caller", "self": "self", "value": "callvalue", "time": "timestamp"}
DEPTH = 12


class Unknown(Exception):
    """A term that no text can express."""


class Speech:
    """Terms as text, over the words that exist at the path `p`."""
    def __init__(self, p):
        self.p, self.args, self.loads = p, [], []

    def atom(self, a):
        if isinstance(a, int):
            return str(a)
        if a not in self.args:
            self.args.append(a)
        return f"$a{self.args.index(a)}"

    def words(self, xs):
        parts = [f"{self.atom(x)}*{1 << 256*i}" if i else self.atom(x) for i, x in enumerate(xs) if x != 0 or not i]
        return parts[0] if len(parts) == 1 else f"({' + '.join(parts)})"

    def number(self, t, depth=DEPTH):
        t = self.p.simplify(t)
        if value(t) is not None:
            return str(value(t))
        if t.op == "word":
            return self.words(t.args[0])
        if t.op in RELATIONS:
            return f"ite({self.condition(t, depth)}, 1, 0)"
        have = self.p.done.get(t, {})
        ready = self.words([have[i] for i in range(self.p.width(t))]) if len(have) >= self.p.width(t) else None
        if not depth:
            if ready is None:
                raise Unknown(t.op)
            return ready
        try:
            parts = self.parts(t, depth-1 if ready is None else min(depth-1, 2))
        except Unknown:
            if ready is None:
                raise
            return ready
        return parts if ready is None else f"first({ready}, {parts})"

    def parts(self, t, depth):
        if t.op in SIGNS:
            return f"({self.number(t.args[0], depth)} {SIGNS[t.op]} {self.number(t.args[1], depth)})"
        if t.op == "ite":
            return self.choice(*t.args, depth)
        if t.op == "ctx" and t.args[0] in AMBIENT:
            return f"$e_{AMBIENT[t.args[0]]}"
        if t.op == "read":
            table, keys, version = t.args
            if table in self.p.gen.gone:
                plus, minus = self.p.gen.sums(self.p, table, version)
                return self.number(sub(reduce(add, plus, ZERO), reduce(add, minus, ZERO)), depth)
            keys = tuple(map(value, keys))
            if None not in keys and self.p.versions.get(table, version) == version:
                word = {**self.p.gen.place(table), "keys": keys}
                if word not in self.loads:
                    self.loads.append(word)
                return f"$l{self.loads.index(word)}"
        raise Unknown(t.op)

    def choice(self, c, x, y, depth):
        """A number that depends on a condition. A choice in a text has one comparison."""
        if c.op == "ite" and boolean(c):
            a, u, v = c.args
            return self.choice(a, *(x if w is ONE else y if w is ZERO else ("ite", w, x, y) for w in (u, v)), depth)
        if isinstance(x, tuple) or isinstance(y, tuple) or c.op in RELATIONS:
            x, y = (self.choice(*w[1:], depth) if isinstance(w, tuple) else self.number(w, depth) for w in (x, y))
            return f"ite({self.condition(c, depth)}, {x}, {y})"
        return f"ite({self.number(c, depth)} = 0, {self.number(y, depth)}, {self.number(x, depth)})"

    def condition(self, c, depth=DEPTH):
        c = self.p.simplify(c)
        if value(c) is not None:
            return "0 = 0" if value(c) else "0 = 1"
        if c.op in RELATIONS:
            return f"({self.number(c.args[0], depth)} {RELATIONS[c.op]} {self.number(c.args[1], depth)})"
        if c.op == "ite" and boolean(c):
            a, x, y = c.args
            a, x, y = (self.condition(u, depth) for u in (a, x, y))
            if c.args[1] is ZERO and c.args[2] is ONE:
                return f"(not ({a}))"
            if c.args[2] is ZERO:
                return f"({a} and {x})"
            if c.args[1] is ONE:
                return f"({a} or {y})"
            return f"((({a}) and ({x})) or ((not ({a})) and ({y})))"
        return f"(not ({self.number(c, depth)} = 0))"

    def needs(self, obligations):
        """What a computation has checked."""
        out = []
        for o in obligations:
            if o[0] == "need":
                out.append(self.condition(o[1]))
            else:
                for c, os in ((self.condition(o[1]), o[2]), (f"(not {self.condition(o[1])})", o[3])):
                    out += [f"({c} => {x})" for x in self.needs(os)]
        return [x for x in out if x != "0 = 0"]

    def emit(self, p, laws, gives=0):
        """The note, at the path that goes on after the conditional."""
        if laws:
            p.out.append(Node("note", (), tuple(self.args), {"law": "; ".join(laws), "loads": self.loads, "gives": gives},
                              line=p.line))


def value_note(p, before, names, t):
    """The words are the number t."""
    s = Speech(before)
    try:
        words = s.words(names)
        gives = len(s.args)
        s.emit(p, [f"{words} = {s.number(t)}"], gives)
    except Unknown:
        pass


def needs_note(p, before, obligations):
    s = Speech(before)
    try:
        s.emit(p, s.needs(obligations))
    except Unknown:
        pass


# Operations on words as numbers. Division and remainder by zero are zero.
SPOKEN = {"add": f"(({{}} + {{}}) % {1 << 256})", "sub": f"(({{}} + {1 << 256} - {{}}) % {1 << 256})",
          "mul": f"({{}} * {{}} % {1 << 256})", "div": "({} / {})", "mod": "ite({1} = 0, 0, {0} % {1})",
          "lt": "ite({} < {}, 1, 0)", "gt": "ite({1} < {0}, 1, 0)", "le": "ite({} <= {}, 1, 0)", "ge": "ite({1} <= {0}, 1, 0)",
          "eq": "ite({} = {}, 1, 0)", "ne": "ite({} = {}, 0, 1)", "iszero": "ite({} = 0, 1, 0)"}
LONG = 4000


def copied_notes(middle):
    """What the results of operations are that a merge of two conditionals moves into both arms.

    An operand that is such a result itself has a second spelling, because it may not outlive the arms.
    """
    defs, notes = {n.out[0]: n for n in middle if n.out and n.op in SPOKEN}, []
    for out, n in defs.items():
        args = [out]

        def say(a, depth):
            if isinstance(a, int):
                return str(a)
            if a not in args:
                args.append(a)
            name = f"$a{args.index(a)}"
            return f"first({name}, {tell(defs[a], depth-1)})" if a in defs and depth else name

        def tell(n, depth):
            return SPOKEN[n.op].format(*(say(a, depth) for a in n.args))
        law = f"$a0 = {tell(n, DEPTH)}"
        if len(law) <= LONG:
            notes.append(Node("note", (), tuple(args), {"law": law, "loads": [], "gives": 1}, line=n.line))
    return notes
