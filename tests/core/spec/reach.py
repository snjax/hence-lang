"""Find single calls of a Core specification that end in a wanted way, for tests only.

A certificate covers every call that starts in a state allowed by the types and
the invariants, at any block time and with any answers that match the ABI and
the assumptions of the source. The
search draws such calls at random, with a preference for limits, equal numbers
and the constants of the source. It never proves that something is impossible.
"""
import itertools
from random import Random

from simulate import Revert, Run, Stuck, World, accepts, bound, wire

ME = 7
PEOPLE = (0, 1, 2, 3, ME, 2**160 - 1)
WORD = 2**256


def constants(node):
    if isinstance(node, bool) or node is None:
        return set()
    if isinstance(node, int):
        return {node}
    items = node.values() if isinstance(node, dict) else node if isinstance(node, list) else ()
    return set().union(*map(constants, items))


def tables(node):
    if isinstance(node, list) and node[:1] == ["read"]:
        return {node[1]}.union(*map(tables, node[2]))
    return set().union(*map(tables, node)) if isinstance(node, list) else set()


def kind(error):
    """The name that the list of revert conditions uses for a failure of the interpreter."""
    text = str(error)
    for start, name in (("undefined", "undefined"), ("no solution", "no-solution"), ("no value", "no-solution"),
                        ("uncovered", "debit"), ("line ", "require"), ("bad call", "abi"),
                        ("call fails", "external-call")):
        if text.startswith(start):
            return name
    if text.endswith(("too large", "leaves its type")):
        return "result-width"
    raise AssertionError(f"unknown failure: {text}")


class Entry(Run):
    """One call whose outgoing calls get prepared answers."""
    largest = 2**4096

    def outside(self, s, ev):
        op, value = s["op"], ev(s["value"])
        target, args = ev(s["target"]) if "target" in s else None, list(map(ev, s.get("args", [])))
        inputs = s["method"]["inputs"] if op == "call" else s.get("inputs", [])
        if not accepts(inputs, args) or value >= WORD:
            raise Revert("argument too large")
        k, fresh, why = len(self.asked), True, self.why(s.get("why"), ev)
        self.asked.append((op, target, value, label(s)[1], args))
        if k == len(self.answers):
            self.answers.append(None)
        elif fits(self.answers[k], s, args):
            fresh = False
        # An answer recorded for another call does not count.
        if fresh:
            # Nothing is claimed after an answer that breaks an assumption.
            tries = (self.reply(s) for _ in range(200))
            self.answers[k] = next((x for x in tries if fits(x, s, args)), None)
        answer = self.answers[k]
        if value > self.purse:
            answer = self.answers[k] = None
        self.purse -= value
        if s.get("during") and answer is not None:
            answer = self.answers[k] = self.window(answer, s["during"])
        if isinstance(answer, dict):
            answer = answer["results"]
        if answer is None:
            raise Revert("call fails", why)
        return answer

    def window(self, answer, names):
        """Others may enter through NAMES before the answer. A new answer asks `guest` who comes."""
        self.commit(False)
        self.updates = []
        if isinstance(answer, dict):
            for visit in answer["visits"]:
                self.visit(visit, names)
        else:
            answer = {"visits": [], "results": answer}
            for visit in iter(lambda: self.guest(self, names), None):
                if self.visit(visit, names) is not None:
                    answer["visits"].append(visit)
        self.state = dict(self.c.state)
        return answer

    def visit(self, visit, names):
        """The results of one call through the window, None if it fails."""
        m = next(m for m in self.c.spec["methods"] if m["signature"] == visit["method"])
        balance = self.purse + visit["value"]
        if m["name"] not in names or balance >= WORD:
            return None
        run, before = Entry(self.w, self.c, visit["sender"], ME, visit["value"]), dict(self.c.state)
        run.prepare({**self.ctx, "sender": visit["sender"], "value": visit["value"], "balance": balance})
        try:
            run.method(m, visit["args"], False)
        except Revert:
            self.c.state = before
            return None
        self.purse = balance
        return run.values

    def prepare(self, ctx, answers=(), reply=None, guest=None):
        self.ctx, self.answers, self.asked, self.purse = ctx, answers if isinstance(answers, list) else [], [], ctx["balance"]
        self.reply, self.guest = reply or plain, guest or (lambda *_: None)

    def commit(self, first):
        """The interpreter finds an unknown from a sum. Find it from a linear equation as well.
        If its only candidate breaks an invariant, the call fails (`commit` in Meaning.lean),
        where the interpreter reports a broken specification. Who names the next version hands
        the call over to it, and that code can refuse."""
        for table, _, _, x in self.updates:
            if table == "$version":
                self.outside({"op": "send", "target": x % 2**160, "value": 0}, lambda n: n)
        unknown = any(how == "solve" for _, _, how, _ in self.updates)
        rules = [i["rule"] for i in self.c.spec["invariants"]]
        for i, (table, keys, how, _) in enumerate(self.updates):
            if how != "solve" or any(r[0] == "sum" and table in (r[1], r[2][1:2] and r[2][1]) for r in rules):
                continue
            rule = next((r[1] for r in rules if r[0] == "holds" and r[1][0] == "eq" and table in tables(r[1])), None)
            if rule is None:
                raise Stuck(f"nothing determines {table}")
            state = dict(self.state)
            for t, k, h, x in self.updates:
                state[t, k] = 0 if h == "solve" else x if h == "set" else state.get((t, k), 0) + (x if h == "add" else -x)
            gaps = []
            for n in (0, 1):
                state[table, keys] = n
                gaps.append(self.eval(rule[1], [], state) - self.eval(rule[2], [], state))
            n, rest = divmod(gaps[0], gaps[0] - gaps[1])
            if rest or n < 0:
                raise Revert("no value satisfies the invariants")
            self.updates[i] = table, keys, "set", n
        try:
            super().commit(first)
        except Revert as e:
            # What the invariants leave for the unknown can be too large for its type. Then no value is right.
            if any(str(e) == f"{table} leaves its type" for table, _, how, _ in self.updates if how == "solve"):
                raise Revert("no value satisfies the invariants")
            raise
        except Stuck as e:
            if unknown and "two updates" not in str(e):
                raise Revert("no value satisfies the invariants")
            raise


class Draw:
    """Random calls of one specification. CLOCK limits block times to 2^CLOCK. The numbers in OTHERS matter as well."""

    def __init__(self, spec, seed, clock=None, honest=False, others=()):
        self.spec, self.rng, self.clock, self.honest = spec, Random(seed), clock, honest
        numbers = [constants([p["constructor"], p["receive"], *p["methods"], [i["rule"] for i in p["invariants"]]]) for p in (spec, *others)]
        self.fixed = sorted(n for n in set().union(*numbers) if n < WORD)
        # What only one version mentions decides where they differ.
        self.fixed += 4 * sorted(n for n in set().union(*numbers) - set.intersection(*numbers) if n < WORD)
        self.near = []

    def number(self, top=None):
        rng, top = self.rng, top or WORD
        for _ in range(50):
            pick = rng.random()
            n = (rng.choice((0, 1, 1, 2, 3)) if pick < .15 else top - rng.choice((1, 1, 2, 1000)) if pick < .22
                 else rng.choice(self.fixed or [1]) if pick < .4 else rng.choice(self.near or [5]) if pick < .65
                 else rng.randrange(2**rng.randrange(1, top.bit_length())))
            if pick > .35 and rng.random() < .4:
                n = rng.choice((n + 1, n - 1, 2 * n, n // 2, n + rng.choice(self.near or [1]), n - rng.choice(self.near or [1])))
            if 0 <= n < top:
                self.near = self.near[-30:] + [n]
                return n
        return 0

    def value(self, type, abi=WORD):
        top = min(bound(type) or WORD, abi or WORD)
        if type == "address":
            return self.rng.choice(PEOPLE)
        if isinstance(type, list) and type[0] == "text":
            return self.rng.choice((0, 1, 2))
        return self.rng.randrange(top) if top <= 16 else self.number(top)

    def slots(self, slots):
        return [self.value(s["type"], wire(s)) for s in slots for _ in range(s.get("count", 1))]

    def fill(self, rows, table):
        """New values for one table, for a few keys."""
        rng = self.rng
        for key in [k for k in rows if k[0] == table["name"]]:
            del rows[key]
        keys = [[]]
        for k in table["keys"]:
            every = range(k[1]) if isinstance(k, list) and k[0] == "index" else (
                rng.sample(PEOPLE, 4) if k == "address" else [0, 1, 2, self.number()])
            keys = [x + [y] for x in keys for y in every]
        style = rng.random()
        for key in keys if style > .08 else ():  # Some tables are empty, some hold only large numbers.
            top = min(bound(table["value"]) or WORD, WORD)
            large = style > .92 and top > 2000 and len(key) < 2
            if n := top - 1 - rng.choice((0, 1, 1000)) if large else self.value(table["value"]):
                rows[table["name"], tuple(key)] = n

    def state(self, rows=None):
        """A state of the declared types that satisfies every invariant, near ROWS if possible."""
        shape = {t["name"]: t for t in self.spec["tables"]}
        if rows is None:
            rows = {}
            for table in shape.values():
                self.fill(rows, table)
        for _ in range(400):
            broken = broken_tables(self.spec, rows)
            if not broken:
                return {k: n for k, n in rows.items() if n}
            for name in sorted(broken):
                self.fill(rows, shape[name])
        return None

    def reply(self, s):
        """None for a failed call. Honest contracts never fail and answer true."""
        rng = self.rng
        if not self.honest and rng.random() < .1:
            return None
        if s["op"] == "send":
            return []
        if s["op"] == "create":
            return [rng.choice(PEOPLE[1:])]
        return [1 if o["type"] == "bool" and (self.honest or rng.random() < .9) else self.value(o["type"], wire(o))
                for o in s["method"]["outputs"] for _ in range(o.get("count", 1))]

    def guest(self, run, names):
        """A call into an open window. What its views answer is a good guess for a payment."""
        if self.rng.random() < .3:
            return None
        methods = [m for m in self.spec["methods"] if m["name"] in names]
        visit = lambda m, value: dict(method=m["signature"], args=self.slots(m["inputs"]), sender=self.rng.choice(PEOPLE), value=value)
        for m in methods:
            if m["view"]:
                self.near += run.visit(visit(m, 0), names) or []
        m = self.rng.choice([m for m in methods if not m["view"]] or methods)
        return visit(m, self.rng.choice(self.near[-3:] + [self.number()]) if m["payable"] else 0)

    def call(self, method):
        """Everything a call depends on. The answers follow while it runs."""
        rng, self.near = self.rng, []
        state = {} if method["name"] == "constructor" else self.state()
        if state is None:
            return None
        self.near += [n for n in state.values() if n > 5]
        value = self.number() if method["payable"] and rng.random() < .8 else 0
        # The balance at entry includes the ether that the call brings.
        balance = min(WORD - 1, value + rng.choice((0, self.number(), self.number(), WORD - 1)))
        owners = [n for (t, _), n in state.items() if n in PEOPLE]
        ctx = {"sender": rng.choice(owners if owners and rng.random() < .6 else PEOPLE), "self": ME, "value": value,
               "balance": balance, "time": self.number(2**self.clock if self.clock else WORD)}
        return {"state": state, "ctx": ctx, "args": self.slots(method["inputs"]), "answers": []}

    def change(self, method, call):
        """The same call with one or two parts replaced."""
        rng, call = self.rng, copy(call)
        self.near = [n for n in (*call["state"].values(), *call["args"]) if n > 5]
        for _ in range(rng.choice((1, 1, 2))):
            part = rng.choice(("state", "state", "ctx", "args", "answers"))
            if part == "state" and call["state"]:
                key = rng.choice(sorted(call["state"]))
                top = min(bound(next(t["value"] for t in self.spec["tables"] if t["name"] == key[0])) or WORD, WORD)
                call["state"][key] = rng.choice((top - 1, top - 1, 0, self.number(top)))
                state = self.state(call["state"])
                if state is None:
                    return None
                call["state"] = state
            elif part == "ctx":
                key = rng.choice(("time", "value") if method["payable"] else ("time",))
                call["ctx"][key] = self.number(2**self.clock if self.clock and key == "time" else WORD)
                call["ctx"]["balance"] = max(call["ctx"]["balance"], call["ctx"]["value"])
            elif part == "args" and call["args"]:
                fresh, k = self.slots(method["inputs"]), rng.randrange(len(call["args"]))
                call["args"][k] = fresh[k]
            elif part == "answers":
                del call["answers"][rng.randrange(len(call["answers"]) + 1):]
        return call


def copy(call):
    return {"state": dict(call["state"]), "ctx": dict(call["ctx"]), "args": list(call["args"]), "answers": list(call["answers"])}


def broken_tables(spec, rows):
    """Tables of the invariants that ROWS violates. A total that is a field of its own is set first."""
    judge = Run(World(), type("C", (), {"state": rows})(), 0, ME, 0)
    found = set()
    for r in (i["rule"] for i in spec["invariants"]):
        if r[0] == "sum":
            total = sum(n for (t, _), n in rows.items() if t == r[1])
            if r[2][0] == "read" and total < WORD:
                rows[r[2][1], ()] = total
            ok = judge.eval(r[2], [], rows) == total
        elif r[0] == "holds":
            ok = judge.eval(r[1], [], rows) == 1
        elif r[0] == "every":
            envs = [[]]
            for top in map(bound, r[1]):
                envs = [e + [k] for e in envs for k in {k for (_, keys) in rows for k in keys} | {99} if top is None or k < top]
            ok = all(judge.eval(r[2], e, rows) == 1 for e in envs)
        else:
            ok = True
        if not ok:
            found |= tables(r[1:]) | ({r[1]} if r[0] == "sum" else set())
    return found


def entry(spec, name):
    """A method by its name in the list of revert conditions."""
    return next(m for m in (spec["constructor"], *filter(None, [spec["receive"]]), *spec["methods"])
                if name in (m["signature"], m["name"]))


def plain(s):
    """The simplest honest answer. A registry knows the caller."""
    if s["op"] == "call":
        return [ME if o["type"] == "address" else 1 for o in s["method"]["outputs"] for _ in range(o.get("count", 1))]
    return [5] if s["op"] == "create" else []


def fits(answer, s, args):
    """Can another contract answer this request like that? A call can always fail."""
    values = answer["results"] if isinstance(answer, dict) else answer
    if values is None or s["op"] == "send":
        return not values
    if s["op"] == "create":
        return len(values) == 1 and values[0] < 2**160
    return accepts(s["method"]["outputs"], values) and lawful(s["trust"], args, values)


def lawful(trust, args, values):
    if trust[0] != "assumed":
        return True
    try:
        return Run(World(), type("C", (), {"state": {}})(), 0, ME, 0).eval(trust[2], [*args, *values], {}) == 1
    except Revert:
        return False


def label(s):
    return s["op"], s["method"]["signature"] if s["op"] == "call" else s.get("contract")


def same_answers(asked, answers):
    """Answer the calls of another version as in the first one, whatever their order."""
    known = {}
    for (op, _, _, name, *_), answer in zip(asked, answers):
        known.setdefault((op, name), []).append(answer)
    return lambda s: known[label(s)].pop(0) if known.get(label(s)) else plain(s)


def play(spec, method, call, reply=None, guest=None):
    """How the call ends and what it asks other contracts. Missing answers come from REPLY and are added to CALL."""
    end, run = start(spec, method, call, reply, guest)
    return end, run.asked


def start(spec, method, call, reply=None, guest=None):
    """How the call ends, and the run itself."""
    contract = type("Contract", (), {})()
    contract.spec, contract.state, contract.running = spec, dict(call["state"]), False
    contract.types = {t["name"]: t["value"] for t in spec["tables"]}
    run = Entry(World(), contract, 0, ME, 0)
    run.prepare(call["ctx"], call["answers"], reply, guest)
    try:
        values = run.method(method, call["args"], method["name"] == "constructor")
        end = "done", {k: n for k, n in contract.state.items() if n}, values, run.w.logs
    except Revert as e:
        end = "fail", kind(e), e.why
        # The changes could not be booked. Then no single statement has failed.
        run.booking = str(e).startswith(("uncovered", "no value")) or str(e).endswith("leaves its type")
    except Stuck as e:
        end = "stuck", str(e)
    del call["answers"][len(run.asked):]
    return end, run


def parts(node):
    """An expression or a statement with everything in it, but without the statements of its blocks."""
    yield node
    for x in (v for k, v in node.items() if k not in ("yes", "no", "body")) if isinstance(node, dict) else node if isinstance(node, list) else ():
        yield from parts(x)


def holds(run, place, booking, cause):
    """Is this reason true where the run has failed? PLACE is a statement with its line, its variables and the branches
    on the way, BOOKING says that its update could not be booked. This is `Revert.Holds` in Explained.lean, but the
    reason has to belong to this statement and not only to its line."""
    s, _, env, path = place
    kind, *xs = cause["cause"]
    ev = lambda e: run.eval(e, env)
    written = lambda: s["op"] == "write" and [s["table"], s["keys"]] == xs[:2]
    try:
        if s is None:
            return kind == "ether" and run.ctx["value"] > 0 or kind == "arguments"
        rest = cause["path"][len(path):]
        if cause["path"][:len(path)] != list(path) or any(bool(ev(test)) != taken for test, taken in rest):
            return False
        if kind == "require":
            return s["op"] == "require" and s["test"] == xs[0] and not ev(xs[0])
        if kind == "undefined":
            # Several operations of one expression can be undefined for the same call. Then each of them is a reason, but
            # only if both operands have values, as `Lacks` in Explained.lean says.
            op, x, y = xs[0]
            a, b = ev(x), ev(y)
            return not booking and any(e == xs[0] for e in parts(s)) and (a < b if op == "sub" else b == 0)
        if kind == "unsolvable":
            return s["op"] == "choose" and [s["choice"], s["test"]] == xs
        if kind == "large":
            return not booking and any(e == xs[1] for e in parts(s)) and ev(xs[1]) >= xs[0]
        if kind in ("call", "send", "create"):
            name = [s["method"]["signature"], s["target"]] if kind == s["op"] == "call" else [s.get("target" if kind == "send" else "contract")]
            return s["op"] == kind and name == xs
        if booking and kind in ("uncovered", "outside", "unbalanced") and written():
            keys, start = tuple(map(ev, xs[1])), run.state
            mine = [(how, x) for table, ks, how, x in run.updates if (table, ks) == (xs[0], keys)]
            total = {h: sum(x for how, x in mine if how == h) for h in ("add", "sub")}
            if kind == "uncovered":
                return s["change"] == ["sub", xs[2]] and total["sub"] > start.get((xs[0], keys), 0)
            if kind == "unbalanced":
                return s["change"][0] == "solve"
            after = next((x for how, x in mine if how == "set"), start.get((xs[0], keys), 0) - total["sub"] + total["add"])
            return s["change"][0] in ("set", "add") and xs[2] is not None and after >= xs[2]
    except (Revert, IndexError):
        # An operand is undefined itself, or it needs a variable that does not exist yet.
        pass
    return False


def blamed(rows, end, run):
    """The positions in ROWS, the listed reasons of the method with their causes, that explain how this call has ended."""
    if end[0] != "fail":
        return []
    last = run.wrote[len(run.wrote) - len(run.updates):]
    places = last if run.booking else [(run.at, run.line, run.env, run.path)]
    # The next version refuses after the last statement.
    refused = not run.booking and any(table == "$version" for table, *_ in run.updates) and end[1] == "external-call"
    return [i for i, r in enumerate(rows) if r["kind"] == end[1] and any(refused if cause["cause"] == ["handover"] else
        r["line"] in (None, place[1]) and holds(run, place, run.booking, cause) for place in places for cause in r["causes"])]


def converted(old, new, call):
    """The state after the version NEW has replaced OLD in the state of this call. Both are versions as
    `core_spec.lean --version` prints them."""
    world, contract = World(), type("Contract", (), {})()
    contract.spec, contract.state, contract.running = {**old["spec"], "upgradeable": old["upgradeable"]}, dict(call["state"]), False
    contract.types = {t["name"]: t["value"] for t in old["spec"]["tables"]}
    world.at[ME] = contract
    sender = Run(world, contract, 0, ME, 0).eval(old["upgradeable"]["who"], [])
    world.upgrade(sender, ME, {**new["spec"], "upgrade": new["upgrade"]})
    return world.at[ME].state


def upgraded(old, new, call):
    """What goes wrong if the version NEW replaces OLD in the state of this call, or None."""
    try:
        after = converted(old, new, call)
    except Stuck as e:
        return str(e)
    known = {k for _, keys in call["state"] for k in keys} | {0, 1}
    later = {m["signature"]: m for m in new["spec"]["methods"] if m["view"] and m["signature"] not in new["upgrade"]["except"]}
    for m in old["spec"]["methods"]:
        if m["view"] and m["signature"] in later:
            tops = [min(bound(s["type"]) or WORD, wire(s) or WORD) for s in m["inputs"] for _ in range(s.get("count", 1))]
            for args in itertools.islice(itertools.product(*(sorted(n for n in known if n < top) for top in tops)), 500):
                ends = [play(spec, method, {**call, "state": state, "args": list(args), "answers": []})[0]
                        for spec, method, state in ((old["spec"], m, call["state"]), (new["spec"], later[m["signature"]], after))]
                if ends[0][0] != ends[1][0] or ends[0][0] == "done" and ends[0][2] != ends[1][2]:
                    return f"{m['signature']} changes for {list(args)}"
    return None


def allowed(spec, name, call, clock=None):
    """Can a transaction start like this? Before a constructor there is no state."""
    rows, ctx = dict(call["state"]), call["ctx"]
    start = not rows if name == "constructor" else (
        not broken_tables(spec, rows) and {k: n for k, n in rows.items() if n} == call["state"])
    return start and ctx["value"] <= ctx["balance"] < WORD and ctx["time"] < 2 ** (clock or 256)


def shrink(spec, name, call, holds):
    """Smaller numbers and fewer rows with the same effect. HOLDS judges a call."""
    def attempt(new):
        return allowed(spec, name, new) and holds(copy(new))

    for _ in range(3):
        before = copy(call)
        for part in ("state", "args", "ctx", "answers"):
            for key in list(call[part]) if isinstance(call[part], dict) else range(len(call[part])):
                spots = [(part, key)] if part != "answers" else [(part, key, k) for k in range(len(call[part][key]) if isinstance(call[part][key], list) else 0)]
                for spot in spots:
                    old = call[part][key] if len(spot) == 2 else call[part][key][spot[2]]
                    if key == "self" or not isinstance(old, int):
                        continue
                    round_ = [10**k for k in range(len(str(old)))]
                    tries = {0, 1, 2, 3, *round_, *(old // r * r for r in round_), *([WORD - 1] if old > 2**200 else [])}
                    for n in sorted(tries - {old}, key=lambda n: (len(str(n).rstrip("0")), n)):
                        if n > old and n != WORD - 1:
                            continue
                        new = copy(call)
                        if len(spot) == 3:
                            new[part][key] = [n if k == spot[2] else x for k, x in enumerate(new[part][key])]
                        elif n == 0 and part == "state":
                            del new[part][key]
                        else:
                            new[part][key] = n
                        if attempt(new):
                            call = new
                            break
        if call == before:
            break
    return call


def pack(call):
    return {**call, "state": [[t, list(keys), n] for (t, keys), n in sorted(call["state"].items())]}


def unpack(call):
    return {**copy({**call, "state": {}}), "state": {(t, tuple(keys)): n for t, keys, n in call["state"]}}
