"""Structured SSA over 256-bit words: text form, JSON form and validation.

The format is described in design/CoreHints.md. Arguments are SSA names or
integers. Nothing in the IR fails implicitly.
"""
from contextlib import contextmanager
from dataclasses import dataclass, field
import json
import re

from .evm import MAX, WORD, keccak, selector, topic

PURE = {"add": 2, "sub": 2, "mul": 2, "div": 2, "mod": 2, "addmod": 3, "mulmod": 3, "mulhi": 2, "divwide": 3, "muldiv": 3,
        "lt": 2, "gt": 2, "le": 2, "ge": 2, "eq": 2, "ne": 2, "iszero": 1, "slt": 2, "sgt": 2,
        "and": 2, "or": 2, "xor": 2, "not": 1, "shl": 2, "shr": 2, "byte": 2, "copy": 1}
ENV = {"caller": 0, "callvalue": 0, "self": 0, "timestamp": 0}
# After lowering: what a hole in the code holds, by its number and width, and what one of several holds, by the first number and an index
GRAVEN = "hole", "pick"
READ = {"selfbalance": 0, "balance": 1, "extcodesize": 1,
        # The encoded arguments of a method or constructor: a word at any offset, and the number of bytes
        "argword": 1, "argsize": 0}
EXITS = ("return", "revert", "returndata")
# What the annotations of a loop may say, see design/CoreHints.md
NOTES = "invariant", "limits", "measure", "bound", "solver", "below", "above", "top", "test"
ENDS = EXITS + ("yield", "break", "continue")


class IRError(ValueError):
    pass


class TooLong(IRError):
    """No form of the contract is short enough for the chain. The shortest one has so many `bytes`."""
    def __init__(self, text, bytes):
        super().__init__(text)
        self.bytes = bytes


@contextmanager
def located(where):
    """Notes in an exception the method and line that were compiled, so that a mistake of this program can name them too."""
    try:
        yield
    except Exception as exc:
        if not hasattr(exc, "where"):
            exc.where = where()
        raise


@dataclass
class Node:
    op: str
    out: tuple = ()
    args: tuple = ()
    attrs: dict = field(default_factory=dict)
    blocks: tuple = ()
    line: int = 0


# The word that closes a contract during its calls. No name in a source has a dot in front.
LOCK = ".lock"


@dataclass
class Family:
    name: str
    keys: tuple = ()
    fields: tuple = (("", 256),)
    transient: bool = False
    words: tuple = ()       # the names of the fields in each word of a record, the lowest bits first, see share.py


@dataclass
class Event:
    name: str
    types: tuple
    indexed: tuple
    anonymous: bool = False

    @property
    def signature(self):
        return f"{self.name}({','.join(self.types)})"

    @property
    def topic(self):
        return topic(self.signature)

    @property
    def flags(self):
        """Whether each word is a topic."""
        out = []
        for t, i in zip(self.types, self.indexed):
            n = len(flatten(t, "_"))
            if i and n != 1:
                raise IRError(f"event {self.name}: an indexed array is not supported")
            out += [i]*n
        return out


@dataclass
class Method:
    name: str
    params: tuple = ()          # (type, name) before flattening
    returns: tuple = ()
    mutability: str = "nonpayable"
    body: list = field(default_factory=list)
    line: int = 0
    handover: bool = False      # the next version finishes a successful call, see upgrade.py

    @property
    def signature(self):
        return f"{self.name}({','.join(t for t, _ in self.params)})"

    @property
    def selector(self):
        return selector(self.signature)

    def words(self):
        return [w for t, n in self.params for w in flatten(t, n)]


@dataclass
class Function:
    name: str
    params: tuple
    results: int
    body: list
    line: int = 0
    shared: bool = False    # compiled once and called, not expanded
    states: dict | None = None      # what it computes and for which arguments, see `solve.stated`


@dataclass
class Program:
    name: str
    families: dict = field(default_factory=dict)
    events: dict = field(default_factory=dict)
    errors: dict = field(default_factory=dict)      # name -> types
    functions: dict = field(default_factory=dict)
    methods: list = field(default_factory=list)
    constructor: Method = None
    receive: Method = None
    any: bool = False           # `receive` also answers every call that names no method
    version: int = 0            # not zero if the code can be replaced, see upgrade.py
    follows: dict = None        # for a second version the method that changes the storage, see upgrade.py
    logical: bool = False       # fields carry the full names of specification tables
    library: dict = field(default_factory=dict)     # contract -> (creation code, its distance from the end of this one)
    windows: dict = field(default_factory=dict)     # value of the lock -> methods that are open then
    tops: dict = field(default_factory=dict)        # the largest value of a field, as far as the invariants say, see share.py
    sizes: dict = field(default_factory=dict)       # field -> how many values each of its keys has, if all are few
    rows: frozenset = frozenset()           # fixed fields that the code copies from one place behind it, see choose.gather
    others: tuple = field(default=(), compare=False, repr=False)    # each call lowers this contract with one more field computed
    # Sums that need a slot at least to refuse a write at the limit of their type, each with the line of such a write.
    kept: dict = field(default_factory=dict, compare=False)
    estimated: bool = field(default=False, compare=False)    # uses trial rounds before exact root tests
    clock: int | None = field(default=None, compare=False)  # explicit block-time width, never a bound on calldata
    limbs: frozenset = field(default_factory=frozenset, compare=False)  # immutable scalars in two words
    assignments: frozenset = field(default_factory=frozenset, compare=False)  # only direct sets, never deltas
    coordinates: dict = field(default_factory=dict, compare=False)  # per-key ceilings from invariants
    notes: list = field(default_factory=list)       # what the certificate still has to prove, for the reader of a failure


def flatten(type, name):
    """Words of an ABI value in the head: one per element of a fixed array, for a string its offset."""
    if type == "string":
        return [("uint256", name)]
    if type == "(uint256,uint256)":
        return [("uint256", name+"_high"), ("uint256", name+"_low")]
    m = re.fullmatch(r"(.*)\[(\d+)\]", type)
    if not m:
        scalar_bits(type)
        return [(type, name)]
    return [w for i in range(int(m[2])) for w in flatten(m[1], f"{name}_{i}")]


def scalar_bits(type):
    if type == "address":
        return 160
    if type == "bool":
        return 1
    m = re.fullmatch(r"(uint|int|bytes)(\d+)", type)
    if m and m[1] == "bytes" and 1 <= int(m[2]) <= 32:
        return 8*int(m[2])
    if m and m[1] != "bytes" and int(m[2]) % 8 == 0 and 8 <= int(m[2]) <= 256:
        return int(m[2])
    raise IRError(f"unsupported ABI type {type}")


def valid_word(type, x):
    """Whether x is a canonical ABI encoding of a value of this type."""
    bits = scalar_bits(type)
    if type.startswith("bytes"):
        return x % (1 << (256-bits)) == 0
    if type.startswith("int"):
        return x < 1 << (bits-1) or x >= WORD - (1 << (bits-1))
    return x < 1 << bits


# Text form

TOKEN = re.compile(r"""[ \t\r]+|\#[^\n]*|(?P<nl>\n)|(?P<str>"[^"\n]*")|(?P<num>0x[0-9a-fA-F]+|\d+e\d+|\d+)
                     |(?P<id>[A-Za-z_$][\w$.']*)|(?P<sym>->|[()\[\]{}=,:])""", re.X)


def number(text):
    if text.startswith("0x"):
        return int(text, 16)
    if "e" in text:
        a, b = text.split("e")
        return int(a)*10**int(b)
    return int(text)


class Parser:
    def __init__(self, text):
        self.toks, pos, line = [], 0, 1
        while pos < len(text):
            m = TOKEN.match(text, pos)
            if not m:
                raise IRError(f"line {line}: unexpected {text[pos]!r}")
            if m.lastgroup:
                self.toks.append((m.lastgroup, m.group(), line))
            line += m.group().count("\n")
            pos = m.end()
        self.toks.append(("eof", "", line))
        self.i, self.fresh = 0, 0

    @property
    def tok(self):
        return self.toks[self.i][1] if self.toks[self.i][0] != "nl" else "\n"

    @property
    def kind(self):
        return self.toks[self.i][0]

    @property
    def line(self):
        return self.toks[self.i][2]

    def fail(self, what):
        raise IRError(f"line {self.line}: expected {what}, got {self.tok!r}")

    def next(self):
        t = self.toks[self.i][1]
        self.i += 1
        return t

    def at(self, t):
        return self.tok == t and self.kind != "str"

    def eat(self, t):
        if self.at(t):
            self.i += 1
            return True
        return False

    def need(self, t):
        if not self.eat(t):
            self.fail(repr(t))

    def ident(self):
        if self.kind != "id":
            self.fail("a name")
        return self.next()

    def lines(self):
        while self.kind == "nl":
            self.i += 1

    def list(self, close, item):
        xs = []
        while not self.eat(close):
            xs.append(item())
            if not self.eat(","):
                self.need(close)
                break
        return xs

    def type(self):
        t = self.ident()
        while self.eat("["):
            t += f"[{self.next()}]"
            self.need("]")
        return t

    # Expressions flatten into temporaries.
    def temp(self):
        self.fresh += 1
        return f"t'{self.fresh}"

    def atom(self, out):
        if self.eat("("):
            line = self.line
            node = self.operation(out, line)
            self.need(")")
            name = self.temp()
            node.out = (name,)
            out.append(node)
            return name
        if self.kind == "num":
            v = number(self.next())
            if v >= WORD:
                raise IRError(f"line {self.line}: literal exceeds a word")
            return v
        if self.at("MAX"):
            self.next()
            return MAX
        if self.tok in ENV and self.kind == "id":
            name = self.temp()
            out.append(Node(self.next(), (name,), line=self.line))
            return name
        return self.ident()

    def access(self, out):
        family = self.ident()
        keys, name = [], ""
        if "." in family:
            family, name = family.split(".", 1)
        if self.eat("["):
            keys = self.list("]", lambda: self.atom(out))
            if self.kind == "id" and self.tok.startswith("."):
                name = self.next()[1:]
            elif self.eat(":"):
                name = self.ident()
        return family, tuple(keys), name

    def operation(self, out, line):
        op = self.ident()
        arity = {**PURE, **ENV, **READ}
        if op in arity:
            return Node(op, args=tuple(self.atom(out) for _ in range(arity[op])), line=line)
        if op in ("sload", "tload"):
            f, keys, name = self.access(out)
            return Node(op, args=keys, attrs={"family": f, "field": name}, line=line)
        if op == "aload":
            name = self.ident()
            return Node(op, args=(self.atom(out),), attrs={"array": name}, line=line)
        if op == "invoke":
            name = self.ident()
            self.need("(")
            return Node(op, args=tuple(self.list(")", lambda: self.atom(out))),
                        attrs={"function": name}, line=line)
        if op in ("call", "staticcall"):
            if self.kind != "str":
                self.fail("a quoted signature")
            sig = self.next()[1:-1]
            self.need("(")
            args = self.list(")", lambda: self.atom(out))
            self.need_word("at")
            target, value = self.atom(out), 0
            if op == "call" and self.eat("value"):
                value = self.atom(out)
            return Node(op, args=(target, value, *args), attrs={"signature": sig}, line=line)
        if op == "create":
            name = self.ident()
            self.need("(")
            args = self.list(")", lambda: self.atom(out))
            value = self.atom(out) if self.eat("value") else 0
            return Node(op, args=(value, *args), attrs={"name": name}, line=line)
        raise IRError(f"line {line}: unknown operation {op}")

    def need_word(self, w):
        if not self.eat(w):
            self.fail(repr(w))

    def failure(self, out):
        """An error name with arguments, a quoted reason, or nothing."""
        if self.kind == "str":
            return {"reason": self.next()[1:-1]}, ()
        if self.kind == "id":
            name = self.next()
            self.need("(")
            return {"error": name}, tuple(self.list(")", lambda: self.atom(out)))
        return {}, ()

    def block(self):
        self.need("{")
        out = []
        self.lines()
        while not self.eat("}"):
            self.statement(out)
            if not self.at("}"):
                if self.kind != "nl":
                    self.fail("end of line")
            self.lines()
        return out

    def statement(self, out):
        line, t = self.line, self.tok
        if t in ("return", "yield", "break", "continue"):
            self.next()
            args = []
            while self.kind not in ("nl", "eof") and not self.at("}"):
                args.append(self.atom(out))
                self.eat(",")
            out.append(Node(t, args=tuple(args), line=line))
        elif t == "returndata":
            self.next()
            out.append(Node(t, attrs={"data": self.next()[2:]}, line=line))
        elif t == "revert":
            self.next()
            attrs, args = self.failure(out)
            out.append(Node(t, args=args, attrs=attrs, line=line))
        elif t == "require":
            self.next()
            cond = self.atom(out)
            inner = []
            attrs, args = self.failure(inner) if self.eat("else") else ({}, ())
            out.append(Node("if", args=(cond,), line=line, blocks=(
                [Node("yield", line=line)], inner + [Node("revert", args=args, attrs=attrs, line=line)])))
        elif t in ("sstore", "tstore"):
            self.next()
            f, keys, name = self.access(out)
            out.append(Node(t, args=(*keys, self.atom(out)), attrs={"family": f, "field": name}, line=line))
        elif t == "log":
            self.next()
            name = self.ident()
            self.need("(")
            out.append(Node(t, args=tuple(self.list(")", lambda: self.atom(out))),
                            attrs={"event": name}, line=line))
        elif t == "array":
            self.next()
            name = self.ident()
            self.need("[")
            size = number(self.next())
            self.need("]")
            out.append(Node(t, attrs={"array": name, "size": size}, line=line))
        elif t == "astore":
            self.next()
            name = self.ident()
            out.append(Node(t, args=(self.atom(out), self.atom(out)), attrs={"array": name}, line=line))
        elif t == "if":
            out.append(self.conditional(out, ()))
        elif t == "loop":
            out.append(self.loop(out, ()))
        elif t in ("call", "invoke"):
            node = self.operation(out, line)
            out.append(node)
        else:
            names = self.list(")", self.ident) if self.eat("(") else [self.ident()]
            self.need("=")
            if self.at("if"):
                out.append(self.conditional(out, tuple(names)))
            elif self.at("loop"):
                out.append(self.loop(out, tuple(names)))
            elif self.kind == "num" or self.at("MAX") or self.toks[self.i+1][0] in ("nl",) and self.tok not in ENV and self.tok not in READ:
                out.append(Node("copy", tuple(names), (self.atom(out),), line=line))
            else:
                node = self.operation(out, line)
                node.out = tuple(names)
                out.append(node)

    def conditional(self, out, names):
        line = self.line
        self.need("if")
        cond = self.atom(out)
        a = self.block()
        b = self.block() if self.eat("else") else []
        for x in (a, b):
            if not x or x[-1].op not in ENDS:
                x.append(Node("yield", line=line))
        return Node("if", names, (cond,), blocks=(a, b), line=line)

    def loop(self, out, names):
        line = self.line
        self.need("loop")
        self.need("(")

        def var():
            n = self.ident()
            self.need("=")
            return n, self.atom(out)
        pairs = self.list(")", var)
        attrs = {"vars": tuple(n for n, _ in pairs)}
        while not self.at("{"):
            word = self.ident()
            if word not in NOTES:
                self.fail("a loop hint")
            attrs[word] = self.next()[1:-1] if self.kind == "str" else number(self.next())
        return Node("loop", names, tuple(v for _, v in pairs), attrs, (self.block(),), line)

    def params(self):
        self.need("(")

        def param():
            t = self.type()
            return t, self.ident()
        return tuple(self.list(")", param))

    def program(self):
        self.lines()
        self.need("contract")
        p = Program(self.ident())
        while True:
            self.lines()
            if self.kind == "eof":
                break
            line, word = self.line, self.ident()
            if word in ("storage", "transient"):
                name = self.ident()
                keys = tuple(self.list(")", self.type)) if self.eat("(") else ()
                fields = (("", 256),)
                if self.eat("{"):
                    def one():
                        self.lines()
                        n = self.ident()
                        bits = number(self.next()) if self.eat(":") else 256
                        self.lines()
                        return n, bits
                    fields = tuple(self.list("}", one))
                p.families[name] = Family(name, keys, fields, word == "transient")
            elif word == "event":
                name = self.ident()
                self.need("(")

                def one():
                    return self.eat("indexed"), self.type()
                args = self.list(")", one)
                p.events[name] = Event(name, tuple(t for _, t in args), tuple(i for i, _ in args))
            elif word == "error":
                name = self.ident()
                self.need("(")
                p.errors[name] = tuple(self.list(")", self.type))
            elif word in ("function", "shared"):
                if word == "shared":
                    self.need("function")
                name = self.ident()
                self.need("(")
                params = tuple(self.list(")", self.ident))
                self.need("->")
                results = number(self.next())
                p.functions[name] = Function(name, params, results, self.block(), line, word == "shared")
            elif word in ("method", "constructor", "receive"):
                name = self.ident() if word == "method" else word
                m = Method(name, self.params() if word != "receive" else (), line=line)
                if word == "receive":
                    m.mutability = "payable"
                while not self.at("{"):
                    w = self.ident()
                    if w == "returns":
                        self.need("(")
                        m.returns = tuple(self.list(")", self.type))
                    elif w in ("view", "payable", "nonpayable"):
                        m.mutability = w
                    else:
                        self.fail("a method attribute")
                m.body = self.block()
                if word == "method":
                    p.methods.append(m)
                else:
                    setattr(p, word, m)
            else:
                raise IRError(f"line {line}: unknown declaration {word}")
        return p


def parse(text):
    p = Parser(text).program()
    validate(p)
    return p


# Validation

def static_words(types):
    return [t for x in types for t, _ in flatten(x, "_")]


def arguments(signature):
    inner = signature[signature.index("(")+1:-1]
    if "string" in inner:
        raise IRError(f"dynamic arguments of {signature} are not supported")
    return [t for t in re.sub(r"[()]", "", inner).split(",") if t]       # a pair is two words in a row


def ends(block):
    return bool(block) and block[-1].op in ENDS


def validate(p):
    for m in [*p.methods, *(x for x in (p.constructor, p.receive) if x)]:
        names = [n for _, n in m.words()]
        kind = "constructor" if m is p.constructor else "method"
        # The size of an answer with strings is only known at run time.
        results = None if "string" in m.returns else len(static_words(m.returns))
        body(p, m.body, set(), set(names), {}, kind, results, None, m.name)
    for f in p.functions.values():
        body(p, f.body, set(), set(f.params), {}, "function", f.results, None, f.name)
    seen = {}
    for m in p.methods:
        if m.selector in seen:
            raise IRError(f"selector clash: {m.signature} and {seen[m.selector]}")
        seen[m.selector] = m.signature


def body(p, nodes, defined, scope, arrays, kind, results, loop, where, yields=None):
    """Check scoping, arity and termination. Returns whether control can fall out."""
    scope, arrays = set(scope), dict(arrays)
    falls = False

    def bad(n, why):
        raise IRError(f"{where}, line {n.line}: {why}")

    for i, n in enumerate(nodes):
        if n.op == "note":
            continue
        for a in n.args:
            if isinstance(a, int):
                if not 0 <= a < WORD:
                    bad(n, f"literal {a} is not a word")
            elif a not in scope:
                bad(n, f"undefined value {a}")
        if n.op in ENDS and i != len(nodes)-1:
            bad(n, f"code after {n.op}")
        arity = {**PURE, **ENV, **READ}
        outs = 1
        if n.op in arity:
            if len(n.args) != arity[n.op]:
                bad(n, f"{n.op} takes {arity[n.op]} arguments")
        elif n.op in ("sload", "sstore", "tload", "tstore"):
            f = p.families.get(n.attrs["family"])
            if not f or f.transient != (n.op[0] == "t"):
                bad(n, f"unknown {'transient' if n.op[0] == 't' else 'storage'} family {n.attrs['family']}")
            store = n.op.endswith("store")
            if len(n.args) != len(f.keys) + store:
                bad(n, f"{f.name} takes {len(f.keys)} keys")
            if n.attrs.get("field", "") not in dict(f.fields):
                bad(n, f"{f.name} has no field {n.attrs.get('field')!r}")
            outs = 0 if store else 1
        elif n.op == "array":
            if n.attrs["array"] in arrays:
                bad(n, f"array {n.attrs['array']} redefined")
            arrays[n.attrs["array"]] = n.attrs["size"]
            outs = 0
        elif n.op in ("aload", "astore"):
            if n.attrs["array"] not in arrays:
                bad(n, f"unknown array {n.attrs['array']}")
            outs = 1 if n.op == "aload" else 0
        elif n.op == "log":
            e = p.events.get(n.attrs["event"])
            if not e or len(e.flags) != len(n.args):
                bad(n, f"event {n.attrs['event']} does not match")
            outs = 0
        elif n.op in ("call", "staticcall"):
            if len(static_words(arguments(n.attrs["signature"] or "()"))) != len(n.args)-2:
                bad(n, "argument count differs from the signature")
            outs = None
        elif n.op == "create":
            outs = 1
        elif n.op == "invoke":
            f = p.functions.get(n.attrs["function"])
            if not f or len(f.params) != len(n.args):
                bad(n, f"function {n.attrs['function']} does not match")
            outs = f.results
        elif n.op == "if":
            ys = [body(p, b, defined, scope, arrays, kind, results, loop, where, len(n.out)) for b in n.blocks]
            falls_here = any(ys)
            if not falls_here and i != len(nodes)-1:
                bad(n, "code after a conditional that never falls through")
            if not falls_here:
                return False
            outs = len(n.out)
        elif n.op == "loop":
            if len(n.attrs["vars"]) != len(n.args):
                bad(n, "loop variables differ from initial values")
            inner = scope | set(n.attrs["vars"])
            for v in n.attrs["vars"]:
                if v in defined or v in scope:
                    bad(n, f"{v} redefined")
                defined.add(v)
            body(p, n.blocks[0], defined, inner, arrays, kind, results, (len(n.args), len(n.out)), where)
            outs = len(n.out)
        elif n.op == "yield":
            if yields is None or len(n.args) != yields:
                bad(n, f"yield of {len(n.args)} values where {yields} are expected")
            return True
        elif n.op in ("break", "continue"):
            if loop is None or len(n.args) != loop[n.op == "break"]:
                bad(n, f"{n.op} does not match its loop")
            return False
        elif n.op == "return":
            if results is not None and len(n.args) != results:
                bad(n, f"return of {len(n.args)} words, expected {results}")
            return False
        elif n.op == "revert":
            e = n.attrs.get("error")
            if e and (e not in p.errors or len(static_words(p.errors[e])) != len(n.args)):
                bad(n, f"error {e} does not match")
            return False
        elif n.op == "returndata":
            return False
        else:
            bad(n, f"unknown operation {n.op}")
        if outs is not None and len(n.out) != outs and not (n.op == "invoke" and not n.out):
            bad(n, f"{n.op} defines {outs} values, not {len(n.out)}")
        for v in n.out:
            if v in defined or v in scope:
                bad(n, f"{v} redefined")
            defined.add(v)
            scope.add(v)
    if yields == 0:
        return True
    if results == 0 and loop is None and yields is None:
        nodes.append(Node("return", line=nodes[-1].line if nodes else 0))
        return False
    raise IRError(f"{where}: a block falls off its end")


# JSON form

def to_json(p):
    def node(n):
        d = {"op": n.op}
        if n.out:
            d["out"] = list(n.out)
        if n.args:
            d["args"] = list(n.args)
        d |= {k: list(v) if isinstance(v, tuple) else v for k, v in n.attrs.items()}
        if n.blocks:
            d["blocks"] = [[node(x) for x in b] for b in n.blocks]
        if n.line:
            d["line"] = n.line
        return d

    def method(m):
        return m and {"name": m.name, "params": [list(x) for x in m.params], "returns": list(m.returns),
                      "mutability": m.mutability, "line": m.line, "body": [node(x) for x in m.body]} | (
                          {"handover": True} if m.handover else {})
    return {"format": "hence-core-ir/1", "name": p.name, "logical": p.logical, **({"version": p.version} if p.version else {}),
            "families": [{"name": f.name, "keys": list(f.keys), "fields": [list(x) for x in f.fields],
                          "transient": f.transient, **({"words": [list(w) for w in f.words]} if f.words else {})} for f in p.families.values()],
            **({"sizes": {k: list(v) for k, v in p.sizes.items()}} if p.sizes else {}),
            "events": [{"name": e.name, "types": list(e.types), "indexed": list(e.indexed)}
                       for e in p.events.values()],
            "errors": {k: list(v) for k, v in p.errors.items()},
            "functions": [{"name": f.name, "params": list(f.params), "results": f.results, "line": f.line,
                           "shared": f.shared, **({"states": f.states} if f.states else {}),
                           "body": [node(x) for x in f.body]} for f in p.functions.values()],
            "methods": [method(m) for m in p.methods],
            "constructor": method(p.constructor), "receive": method(p.receive),
            **({"any": True} if p.any else {})}


def from_json(d):
    if d.get("format") != "hence-core-ir/1":
        raise IRError("expected hence-core-ir/1")
    known = ("op", "out", "args", "blocks", "line")

    def word(a):
        return int(a, 16) if isinstance(a, str) and a.startswith("0x") else a

    def node(x):
        if x["op"] == "note" and "loads" in x:
            # The optimizer uses symbolic keys as dictionary keys after a
            # round trip through ir.json. JSON turns ("word", name) into a list.
            x = x | {"loads": [w | {"keys": [tuple(k) if isinstance(k, list) else k for k in w["keys"]]}
                               for w in x["loads"]]}
        return Node(x["op"], tuple(x.get("out", ())), tuple(word(a) for a in x.get("args", ())),
                    {k: tuple(v) if isinstance(v, list) else v for k, v in x.items() if k not in known},
                    tuple([node(y) for y in b] for b in x.get("blocks", ())), x.get("line", 0))

    def method(m):
        return m and Method(m["name"], tuple(tuple(x) for x in m["params"]), tuple(m["returns"]),
                            m["mutability"], [node(x) for x in m["body"]], m.get("line", 0))
    p = Program(d["name"], logical=d.get("logical", False))
    p.families = {f["name"]: Family(f["name"], tuple(f["keys"]), tuple(tuple(x) for x in f["fields"]),
                                    f.get("transient", False), tuple(map(tuple, f.get("words", ())))) for f in d["families"]}
    p.sizes = {k: tuple(v) for k, v in d.get("sizes", {}).items()}
    p.events = {e["name"]: Event(e["name"], tuple(e["types"]), tuple(e["indexed"])) for e in d["events"]}
    p.errors = {k: tuple(v) for k, v in d["errors"].items()}
    p.functions = {f["name"]: Function(f["name"], tuple(f["params"]), f["results"],
                                       [node(x) for x in f["body"]], f.get("line", 0),
                                       f.get("shared", False), f.get("states")) for f in d["functions"]}
    p.methods = [method(m) for m in d["methods"]]
    p.constructor, p.receive = method(d.get("constructor")), method(d.get("receive"))
    p.any = d.get("any", False)
    validate(p)
    return p


def load(path):
    text = open(path).read()
    return from_json(json.loads(text)) if text.lstrip().startswith("{") else parse(text)
