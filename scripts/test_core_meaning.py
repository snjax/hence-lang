#!/usr/bin/env python3
"""Random contracts: the compiled code against the meaning of the language.

    python3 -B scripts/test_core_meaning.py                           a fixed seed and the seed of the day, about a minute
    python3 -B scripts/test_core_meaning.py --seed 7 --count 20000     a long search
    python3 -B scripts/test_core_meaning.py --seed 7 --only 153        one program again, with its source

A certificate refuses wrong code, but its author only reads that a proof is missing. So this test looks for the mistakes
themselves. It writes ordinary contracts with many branches and fields that depend on each other, compiles them and makes
random calls. Status, returned data, logs and storage have to be those of scripts/core_simulate.py, which knows nothing of
the compiler. Some contracts call a token, which can refuse, answer `false` or nothing, or have too little. Most programs run in the
interpreter of the lowered code, the first ones of each seed also on Anvil.
scripts/test_core_random.py covers the other half, from random lowered code to the bytecode.

A program that differs is made smaller and printed. A crash of the compiler is a failure too, a refusal is only counted.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import islice
import json
from pathlib import Path
import random
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT/"scripts")]
import test_core_pool as pool_test
import test_core_stock as stock_test
from backend.core import chain, codegen, interp, ir, stock

FIELDS = {"a": "uint256", "b": "uint256", "c": "uint128", "d": "uint64", "count": "uint256", "f": "bool", "g": "bool", "h": "address"}
RECORD = {"m": "uint256", "l": "uint128", "ok": "bool", "to": "address"}
ARGUMENTS = {"p": "UInt", "r": "UInt", "u": "uint8", "w": "bool", "k": "address", "z": "Side"}
# An invariant, the field that `= ?` can take from it and how, and changes that keep it
RULES = {
    "sum(Box.m) == a": ("a", "?", {"Box.m": "Box(who).m += n", "a": "a += n"}),
    "b == c + d": ("b", "?", {"c": "c += n", "b": "b += n"}),
    "count * 100 <= a": ("count", "max ?", {}),
    "each x: Box, x.l <= x.m": (None, None, {"Box.m": "Box(who).m += n", "Box.l": "Box(who).l = 0"}),
    "a <= 2^200": (None, None, {}),
    "f || a == 0 || g": (None, None, {"f": "f = true"}),
}

# `mode` says how the next calls end. The event shows their place among the events of the caller.
COIN = """contract Coin {
  entity Holder(owner: address) { units: uint256 }
  state mode: uint8
  event Moved(address, address, UInt)
  error Refused(UInt)
  external set(m: uint8) { mode = m }
  external mint(to: address, n: uint256) { Holder(to).units = n }
  external view balanceOf(owner: address): UInt { require mode != 1 else Refused(7) return Holder(owner).units }
  external transfer(to: address, n: UInt): bool {
    require mode != 2
    if mode == 3 { return false }
    Holder(caller).units -= n
    Holder(to).units += n
    emit Moved(caller, to, n)
    return true
  }
  external transferFrom(from: address, to: address, n: UInt): bool {
    require mode != 2 else Refused(1)
    if mode == 3 { return false }
    Holder(from).units -= n
    Holder(to).units += n
    emit Moved(from, to, n)
    return true
  }
}
"""
# The same token without `false`. Its code has no answer in `transfer`, and its meaning is that of an answer `true`.
SURE = COIN.replace("    if mode == 3 { return false }\n", "")
SILENT = SURE.replace("transfer(to: address, n: UInt): bool {", "transfer(to: address, n: UInt) {").replace("    return true\n", "", 1)
ERC20 = """interface ERC20 {
  view balanceOf(owner: address): UInt
  transfer(to: address, n: UInt): bool
  transferFrom(from: address, to: address, n: UInt): bool
}
"""
# Some tokens return nothing from `transfer`, which counts as `true`. `transferFrom` keeps an answer that has to come.
LENIENT = "  abi { ERC20.transfer(address, uint256): bool? }"


def kind(ty):
    return ty if ty in ("bool", "address") else "number"


class Writer:
    """One random contract as a list of parts (head, body). A statement is a text, or an `if` or `each` as a list."""

    def __init__(self, seed, size):
        self.r, self.names, self.steps = random.Random(seed), 0, []
        size = self.r.randint(1, size)      # short methods as well, where nothing further down hides a mistake
        # Not from `self.r`, so that a contract without a token does not depend on this choice.
        self.token = random.Random(f"{seed}/token").random() < .25
        self.rules = [rule for rule in RULES if self.r.random() < (.4 if rule.startswith("sum") else .15)]
        # Few fields, those of the rules among them, so that the changes of a method depend on each other.
        self.fields = [x for x in FIELDS if re.search(rf"\b{x}\b", " ".join(self.rules)) or self.r.random() < .4] or ["a"]
        self.record = [x for x in RECORD if re.search(rf"\.{x}\b", " ".join(self.rules)) or self.r.random() < .4]
        parts = []
        for i in range(self.r.choice((0, 1, 2))):       # the second one can perform the first one
            parts.append(self.part(f"transition step{i}", 1, 2))
            self.steps.append((f"step{i}", parts[-1][1], self.changed))
        self.parts = parts+[self.part(f"external go{i}", 2, size) for i in range(2)]

    def part(self, head, depth, size):
        # The values of `let`, the places that were changed before, and whether it is a method
        self.known, self.used, self.open = [], [], head.startswith("external")
        changed = set()
        body = self.block(depth, self.r.randint(1, size), changed)
        for rule in self.rules if self.open and self.r.random() < .8 else ():
            field, how, _ = RULES[rule]
            if field and self.allowed("set", field, changed):
                body.append(f"{field} = {how}")
        if self.r.random() < .4 and self.open:
            body.append(f"return ({self.number()}, {self.condition()})")
        self.changed = changed
        return head, body

    # Expressions
    def of(self, name):
        """A place with a value of this kind."""
        fields = [x for x in self.fields if kind(FIELDS[x]) == name]
        entries = [f"Box({who}).{x}" for x in self.record if kind(RECORD[x]) == name for who in ("caller", "caller", "k")]
        members = ["pot[buy]", "pot[sell]", "pot[z]"] if name == "number" else []
        some = [xs for xs in (fields, fields, fields, entries, entries, entries, members) if xs]
        return self.r.choice(self.r.choice(some)) if some else {"bool": "w", "address": "k"}[name]

    def number(self, depth=1):
        k = self.r.random()
        if depth and k < .45:
            return f"({self.number(depth-1)} {self.r.choice('++--*/%')} {self.number(depth-1)})"
        if depth and k < .5:
            return f"(if {self.condition()} then {self.number(0)} else {self.number(0)})"
        if self.known and k < .6:
            return self.r.choice(self.known)
        if self.used and k < .75:
            return self.r.choice(self.used)
        return self.r.choice(["p", "r", "u", "now", "paid", "0", "1", "3", "100"]) if k < .85 else self.of("number")

    def address(self):
        return self.r.choice(["caller", "caller", "k", "zero", "self", self.of("address")])

    def condition(self):
        k = self.r.random()
        if k < .4:
            return f"{self.number(0)} {self.r.choice(['==', '!=', '<', '<=', '>', '>='])} {self.number(0)}"
        if k < .5:
            return f"{self.address()} {self.r.choice(['==', '!='])} {self.address()}"
        return self.r.choice([f"({self.condition()} && {self.condition()})", "w", self.of("bool"), f"!{self.of('bool')}"]) if k < .6 else \
            self.r.choice(["w", self.of("bool")])

    # Statements
    def block(self, depth, count, changed):
        return [self.statement(depth, changed) for _ in range(count)]

    def allowed(self, how, table, changed):
        """An assignment excludes any other change of its field on the same way."""
        if ("set", table) in changed or how == "set" and ("add", table) in changed:
            return False
        changed.add((how, table))
        return True

    def change(self, changed):
        for _ in range(8):
            name = self.r.choice(["number"]*5+["bool", "address"])
            place = self.of(name)
            if place in ARGUMENTS:
                continue
            table = re.sub(r"\(.*\)|\[.*\]", "", place)
            how = "add" if name == "number" and self.r.random() < .55 else "set"
            if self.allowed(how, table, changed):
                value = {"number": self.number, "bool": self.condition, "address": self.address}[name]()
                if name == "number":
                    if how == "set" and self.r.random() < .3:
                        value = f"{place} {self.r.choice('+-**/')} {self.number(0)}"
                    self.used.append(place)
                return f"{place} {self.r.choice(['+=', '-=']) if how == 'add' else '='} {value}"
        return f"emit Seen({self.number()}, {self.address()})"

    def name(self):
        self.names += 1
        self.known.append(f"v{self.names}")
        return self.known[-1]

    def ask(self):
        """A call to the token."""
        k, who, n = self.r.random(), self.address(), self.number(0) if self.r.random() < .4 else self.r.choice(["1", "3", "100", *self.known])
        if k < .3:
            return f"let {self.name()} = call token.balanceOf({who})"
        if k < .8:
            return self.r.choice([f"receive {n} of token", f"receive {n} of token from {who}", f"pay {n} of token", f"pay {n} of token to {who}"])
        return f"require call token.transfer({who}, {n})"+self.r.choice(["", ' else "wrong"', f" else Bad({self.number()})"])

    def statement(self, depth, changed):
        if self.token and self.open and self.r.random() < .2:
            return self.ask()
        k, r = self.r.random(), self.r
        if self.steps and r.random() < .15:
            name, _, does = r.choice(self.steps)
            if not any(("set", t) in changed or how == "set" and ("add", t) in changed for how, t in does):
                changed |= does
                return f"{name}({', '.join(self.number(0) for _ in 'pru')}, {self.condition()}, {self.address()}, {r.choice(['buy', 'sell', 'z'])})"
        if k < .4:
            return self.change(changed)
        if k < .66 and depth:
            head, known, before = f"if {self.condition()}", list(self.known), set(changed)
            yes = self.block(depth-1, r.randint(1, 4), changed)
            self.known, other = list(known), set(before)
            no = self.block(depth-1, r.randint(1, 3), other) if r.random() < .5 else None
            self.known = known
            changed |= other
            return [head, yes, no]
        if k < .78:
            return f"require {self.condition()}"+r.choice(["", "", ' else "wrong"', f" else Bad({self.number()})", f" else Bad({self.number()})"])
        if k < .84:
            value = self.number(2)
            return f"let {self.name()} = {value}"
        if k < .87:
            x, y = self.number(0), self.number()
            v = self.name()
            return f"let {v} = {r.choice(['max ? { %s * %s <= %s }', 'min ? { %s * %s >= %s }']) % (v, x, y)}"
        if k < .9 and self.allowed("set", "pot", changed):
            body = [f"pot[t] {r.choice(['=', '+=', '-='])} {self.number(0)}"]
            return ["each t in Side", [f"require pot[t] {r.choice(['<', '>=', '=='])} {self.number(0)} else Bad(pot[t])", *body][r.randrange(2):], None]
        return f"send({self.address()}, {self.number(0)})" if k > .98 else f"emit Seen({self.number()}, {self.address()})"


def lines(body, pad="    "):
    for s in body:
        if isinstance(s, str):
            yield pad+s
            continue
        head, yes, no = s
        yield f"{pad}{head} {{"
        yield from lines(yes, pad+"  ")
        if no:
            yield pad+"} else {"
            yield from lines(no, pad+"  ")
        yield pad+"}"


PLACE = re.compile(rf"(?<![.\w])(?:Box\((?:caller|k)\)\.({'|'.join(RECORD)})\b|(pot)\[(?:buy|sell|z|t)\]|({'|'.join(FIELDS)})\b)")
CHANGE = re.compile(r"(\S+) (?:=|\+=|-=) ")


def tables(text):
    """The tables whose entries stand in a text."""
    return {f"Box.{m[1]}" if m[1] else m[2] or m[3] for m in PLACE.finditer(text)}


def readable(parts):
    """The same methods as the reader takes them. A line cannot read what an earlier one has changed, so such a value gets a
    name at the start of the method. And a value that nobody uses is shown in an event."""
    steps, out = {}, []
    for head, body in parts:
        old, seen, texts = {}, set(), "\n".join(lines(body))

        def names(text, changed, but=None):
            def one(m):
                table = f"Box.{m[1]}" if m[1] else m[2] or m[3]
                return old.setdefault(m[0], f"o{len(old)+1}") if table in changed and m[0] != but else m[0]
            seen.update(tables(text)-changed)
            return PLACE.sub(one, text)

        def walk(body, changed, but=None):
            """`changed` has the tables that were changed on the way here."""
            for s in body:
                if not isinstance(s, str):
                    test, yes, no = s
                    if test.startswith("each"):      # the second round comes after the first one
                        changed.add("pot")
                        yield [test, list(walk(yes, changed, "pot[t]")), None]
                        continue
                    other, test = set(changed), names(test, changed)
                    yield [test, list(walk(yes, changed)), no and list(walk(no, other))]
                    changed |= other
                elif m := CHANGE.match(s):
                    yield m[0]+names(s[m.end():], changed)
                    changed |= tables(m[1])
                elif (step := s.partition("(")[0]) in steps:
                    reads, does = steps[step]
                    if reads & changed:
                        yield from (f"emit Seen({v}, caller)" for v in re.findall(r"\bv\d+", s) or [0])
                    else:
                        yield names(s, changed)
                        changed |= does
                else:
                    yield names(s, changed, but)
                    v = re.match(r"let (\w+)", s)
                    if v and not re.search(rf"\b{v[1]}\b", texts.replace(s, "")):
                        yield f"emit Seen({v[1]}, caller)"
        changed = set()
        body = list(walk(body, changed))
        out.append((head, [f"let {v} = {place}" for place, v in old.items()]+body))
        if head.startswith("transition"):
            steps[head.split()[1]] = seen | tables(" ".join(old)), changed
    return out


def show(name, rules, parts):
    """The source, with the declarations that it needs and a method that fills the fields."""
    parts = readable(parts)
    text = "\n".join("\n".join(lines(body)) for _, body in parts)
    used = lambda x, where: re.search(rf"(?<![.\w]){x}\b", where)
    bodies, steps = [], {}
    for head, body in parts:
        code = "\n".join(lines(body))
        whole = code+"".join(step for called, step in steps.items() if used(called, code))
        if head.startswith("transition"):
            steps[head.split()[1]] = code
            bodies.append(f"  {head}(p: UInt, r: UInt, u: UInt, w: bool, k: address, z: Side) {{\n{code}\n  }}")
        else:
            given = ", ".join(f"{x}: {t}" for x, t in ARGUMENTS.items() if used(x, code))
            _, how, method = head.partition("external ")
            bodies.append(f"  {how}{'payable ' if used('paid', whole) else ''}{method}({given}) {{\n{code}\n  }}")
    where = text+" "+" ".join(rules)
    fields = {x: t for x, t in FIELDS.items() if used(x, where)}
    record = {x: t for x, t in RECORD.items() if re.search(rf"(Box(\([^()]*\))?|\bx)\.{x}\b", where)}
    kept = {k: v for rule in rules for k, v in RULES[rule][2].items()}
    fill, given = [], ["who: address", "n: uint256"]
    for table, t in [*fields.items(), *((f"Box.{x}", t) for x, t in record.items()), *([("pot", "uint256")] if used("pot", text) else [])]:
        if table in kept:
            fill.append(kept[table])
        elif not any(re.search(rf"\b{table}\b", rule) for rule in rules):
            given.append(f"x{len(given)}: {t}")
            place = "pot[buy]" if table == "pot" else table.replace("Box.", "Box(who).")
            fill.append(f"{place} = x{len(given)-1}")
    out = [f"contract {name} {{", "  enum Side { none, buy, sell }"]
    if used("token", text):
        out = [ERC20+out[0], *out[1:], "  endpoint Token using ERC20", "  state token: Token", "  constructor(t: Token) { token = t }"]
    if record:
        out.append("  entity Box(owner: address) { "+" ".join(f"{x}: {t}" for x, t in record.items())+" }")
    out += [f"  state {x}: {t}" for x, t in fields.items()]+["  state pot: uint256[Side]"]*bool(used("pot", text))
    out += [f"  invariant {rule}" for rule in rules]+["  error Bad(UInt)", "  event Seen(UInt, address)", *bodies]
    out += [LENIENT]*bool(used("token", text))
    return "\n".join([*out, f"  external payable setup({', '.join(given)}) {{ {'  '.join(fill) or 'require n > 0'} }}", "}"])+"\n"


def smaller(body):
    """The body with one statement less, or with one of its arms in place of an `if`."""
    for i, s in enumerate(body):
        a, b = body[:i], body[i+1:]
        yield [*a, *b]
        if isinstance(s, list):
            head, yes, no = s
            if head.startswith("if"):
                yield [*a, *yes, *b]
            if no:
                yield [*a, *no, *b]
                yield [*a, [head, yes, None], *b]
            yield from ([*a, [head, x, no], *b] for x in smaller(yes) if x)
            yield from ([*a, [head, yes, x], *b] for x in smaller(no or []))


def export(texts):
    """The specifications by name, and what the reader says about the others."""
    with TemporaryDirectory(prefix="hence-meaning-") as tmp:
        files = [Path(tmp)/f"{name}.hence" for name in texts]
        for file, text in zip(files, texts.values()):
            file.write_text(text)
        run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", *files], cwd=ROOT, capture_output=True, text=True)
    specs, i, reader = {}, 0, json.JSONDecoder()
    while i < len(run.stdout.rstrip()):
        spec, i = reader.raw_decode(run.stdout, i)
        specs[spec["name"]] = spec
        i += len(run.stdout[i:])-len(run.stdout[i:].lstrip())
    said = dict(re.findall(r"/(\w+)\.hence: (.*)", run.stderr))
    assert len(specs)+len(said) == len(texts), run.stderr[-2000:]
    return specs, said


class Quick:
    """A chain without a node: the interpreter alone, in the place of `chain.Pair`."""
    now = 10**9
    world = None

    def rpc(self, method, address, block):
        account = self.world and self.world.at(int(address, 16))
        return hex(0 if not account else account.balance if method == "eth_getBalance" else account.nonce)


class Interpreter:
    def __init__(self, node, senders):
        self.node, self.world, self.claimed = node, interp.World(), 0
        node.world = self.world
        for s in senders:
            self.world.at(s).balance = 10**24

    def tick(self):
        self.node.now += 1
        self.world.timestamp = self.node.now
        self.world.logs.clear()

    def deploy(self, sender, output, args, value=0):
        self.tick()
        return self.world.deploy(sender, output.program, args, value)

    def call(self, sender, to, data, value):
        self.tick()
        return *self.world.transact(sender, to, data, value), 0


class Slow(Exception):
    pass


def late(*_):
    raise Slow


exact = interp.arithmetic


def lenient(op, args):
    """A long division whose quotient exceeds a word gives 0 here and does not stop the interpreter."""
    try:
        return exact(op, args)
    except interp.Broken:
        return 0


@lru_cache
def coins():
    """What each token means, and the code of it."""
    # The reader takes the name of the file, and all three contracts are called Coin.
    specs = [export({"Coin": text})[0]["Coin"] for text in (COIN, SURE, SILENT)]
    code = [codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False)) for spec in specs]
    return (specs[0], code[0]), (specs[1], code[2])


def beside(node, spec, out, calls, pair):
    """As `check` of test_core_stock.py, next to each of the tokens."""
    return sum((near(node, coin, spec, out, calls//2, pair) for coin in coins()), Counter())


def near(node, coin, spec, out, calls, pair):
    """Random calls next to this token. The states of both contracts are compared."""
    rng, people = random.Random(1), stock_test.PEOPLE
    w, stats = pool_test.Worlds(node, people[:3], pair), Counter()
    token = w.deploy(people[0], *coin)
    a = w.deploy(people[0], spec, out, token)
    if out.hints["calls"] and pair is chain.Pair:
        # The hints say how many calls the dearest way of a method makes. Another way can make more, which the claim leaves out.
        methods, idle = w.pair.claims[a]
        w.pair.claims[a] = {k: gas | {"calls": 1} for k, gas in methods.items()}, idle
    for who in (a, *people[:3]):
        w.call(people[0], token, "mint", who, rng.choice([0, 10**6, 10**12, 2**200]))
    for _ in range(calls):
        sender = rng.choice(people[:3])
        if rng.random() < .15:
            w.call(sender, token, "set", rng.choice([0]*6+[1, 2, 3]))
        m = rng.choice(spec["methods"])
        args = stock_test.arguments(rng, m["inputs"], w.ref.at[a].state, people+[0, a, token])
        value = rng.choice([0, 1, 10**9]) if m["payable"] else rng.choice([0]*20+[1])
        saved, before = {x: (dict(c.state), c.running) for x, c in w.ref.at.items()}, dict(w.ref.ether)
        try:
            ok = w.call(sender, a, m["name"], *args, value=value)
            stats["ok" if ok else "reverted"] += 1
            stats["moved"] += saved[token][0] != w.ref.at[token].state
        except (stock_test.Stuck, stock_test.Unjudged) as e:
            stats["stuck" if isinstance(e, stock_test.Stuck) else "unjudged"] += 1
            for x, c in w.ref.at.items():
                c.state, c.running = saved[x]
            w.ref.ether = before
    return stats


def judge(name, spec, calls, node=None):
    """What happened to one program: a word, and the numbers or the reason."""
    # The code can compute the amount of a change outside of its condition, as in `if c { a += v % b }` with b = 0. If the
    # value is not used, nothing is wrong. The interpreter alone cannot tell. Anvil can: status, answer, logs and storage
    # have to be the same on Anvil, in the interpreter and in the reference, so a value that is used shows up.
    interp.arithmetic = lenient if node else exact
    signal.signal(signal.SIGALRM, late)
    signal.alarm(120)
    try:
        try:
            out = codegen.compile(stock.lower(spec)[0], codegen.Options(packing=False))
        except (ir.IRError, Slow):
            raise
        except Exception as e:
            return "CRASH", f"{type(e).__name__}: {e}"
        chosen = node or Quick(), chain.Pair if node else Interpreter
        if spec["constructor"]["inputs"]:       # only the address of the token
            return "same", beside(chosen[0], spec, out, calls, chosen[1])
        stats = stock_test.check(chosen[0], name, spec, out, calls, 1, pair=chosen[1])
        return "same", stats
    except ir.IRError as e:
        return "refused", str(e).partition("\n")[0]
    except interp.Broken as e:
        return "strict" if "quotient exceeds a word" in str(e) else "DIFFERENT", str(e)
    except AssertionError as e:
        return "DIFFERENT", str(e)
    except Slow:
        return "slow", ""
    finally:
        signal.alarm(0)


def written(seed, i, size):
    w = Writer(f"{seed}/{i}", size)
    return w.rules, w.parts


def batch(job):
    seed, first, count, size, calls = job
    texts = {f"R{i}": show(f"R{i}", *written(seed, i, size)) for i in range(first, first+count)}
    specs, said = export(texts)
    return [(seed, int(n[1:]), *(judge(n, specs[n], calls) if n in specs else ("unread", said[n]))) for n in texts]


def alone(seed, i, size, calls, node=None):
    """One program again, with its source."""
    text = show("One", *written(seed, i, size))
    specs, said = export({"One": text})
    return text, *(judge("One", specs["One"], calls, node) if specs else ("unread", said["One"]))


def shrunk(seed, i, size, calls, seconds=60):
    """The smallest program that still fails in the same way."""
    rules, parts = written(seed, i, size)
    word = lambda text: judge("Small", text, calls)[0]
    start, goal = time.time(), judge("Small", export({"Small": show("Small", rules, parts)})[0]["Small"], calls)[0]
    if goal not in ("DIFFERENT", "CRASH"):      # only the bytecode differs
        return show("Small", rules, parts)

    def candidates():
        yield from ((rules[:j]+rules[j+1:], parts) for j in range(len(rules)))
        for j, (head, body) in enumerate(parts):
            if len(parts) > 1:
                yield rules, parts[:j]+parts[j+1:]
            yield from ((rules, [*parts[:j], (head, x), *parts[j+1:]]) for x in smaller(body) if x)
    while time.time()-start < seconds:
        rest = candidates()
        while some := list(islice(rest, 30)):
            specs, _ = export({f"S{j}": show(f"S{j}", *x) for j, x in enumerate(some)})
            if (found := next((j for j in range(len(some)) if f"S{j}" in specs and word(specs[f"S{j}"]) == goal), None)) is not None:
                rules, parts = some[found]
                break
        else:
            break
    return show("Small", rules, parts)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seed", help="one seed in place of the two")
    ap.add_argument("--count", type=int, default=400, help="programs for each seed")
    ap.add_argument("--only", type=int, help="one program of the seed, by its number")
    ap.add_argument("--size", type=int, default=7, help="the most statements of a method, without those of its branches")
    ap.add_argument("--calls", type=int, default=30)
    ap.add_argument("--anvil", type=int, default=25, help="programs of each seed that also run as bytecode")
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    if a.only is not None:
        text, *found = alone(a.seed, a.only, a.size, a.calls)
        if found[0] == "strict":
            with chain.anvil() as node:
                found = alone(a.seed, a.only, a.size, a.calls, node)[1:]
        print(text, *found, sep="\n")
        sys.exit()
    seeds = [a.seed] if a.seed else ["1", time.strftime("%Y-%m-%d")]
    print("seeds", *seeds, flush=True)
    start, rows = time.time(), []
    jobs = [(s, i, min(50, a.count-i), a.size, a.calls) for i in range(0, a.count, 50) for s in seeds]
    with ProcessPoolExecutor(a.jobs) as pool:
        running = [pool.submit(batch, job) for job in jobs]
        with chain.anvil() as node:
            for s in seeds:
                specs, _ = export({f"R{i}": show(f"R{i}", *written(s, i, a.size)) for i in range(min(a.anvil, a.count))})
                rows += [(s, int(n[1:]), *(w if w == "same" else f"{w} on Anvil" for w in found[:1]), found[1])
                         for n, spec in specs.items() for found in [judge(n, spec, a.calls//2, node)] if found[0] != "refused"]
            onchain, strict = len(rows), 0
            for s, i, *found in (row for job in running for row in job.result()):
                if found[0] == "strict":
                    strict += 1
                    found = alone(s, i, a.size, a.calls, node)[1:]
                rows.append((s, i, *found))
    words = Counter(r[2] for r in rows)
    total = Counter()
    for *_, word, stats in rows:
        if word == "same":
            total.update(stats or {"without a deployment": 1})
    print(f"{len(rows)-onchain} programs in the interpreter and {onchain} on Anvil: {dict(words)}, calls {dict(total)}, {time.time()-start:.0f} s")
    if strict:
        print(f"  {strict} decided on Anvil: the interpreter stops at a long division")
    for why, n in Counter(re.sub(r"\d+", "#", r[3]) for r in rows if r[2] in ("refused", "unread", "slow")).most_common(6):
        print(f"  {n} not compared: {why[:150]}")
    bad = [r for r in rows if r[2].split()[0] in ("DIFFERENT", "CRASH")]
    for s, i, word, why in bad[:5]:
        print(f"\nFAIL {word}, --seed {s} --only {i} --size {a.size}: {why[:400]}\n{shrunk(s, i, a.size, a.calls)}", flush=True)
    # Without enough programs and calls the test would say nothing.
    few = (words["same"] < .9*len(rows) or total["ok"] < 5*words["same"] or total["reverted"] < words["same"]
           or total["moved"] < .1*words["same"])
    if few:
        print("FAIL too few programs or calls were compared")
    sys.exit(bool(bad or few))
