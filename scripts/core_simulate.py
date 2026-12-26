"""An interpreter for exported Core specifications, for tests and for the examples of `hence prove`. No proof uses it.
It follows Hence/Core/Spec/Meaning.lean by hand and is not derived from it.
Differences: a choice is found by bisection, so its condition has to be
monotone, and an unknown field is found from a `sum` invariant only, or taken from `World.solution`.
Every run can be recorded and checked against the semantics, see test_replay.py."""
import itertools, json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Revert(Exception):
    """The transition fails. `why` is the reason, and `spec` is the contract that gives it."""

    def __init__(self, text, why=None):
        super().__init__(text)
        self.why, self.spec = why, None


def spelled(n):
    """The text that a number stands for."""
    size = 0
    while n >= 256**size:
        n, size = n-256**size, size+1
    return n.to_bytes(size, "big")


def words_of(slots, values):
    """Values in the encoding of the interface."""
    kinds, heads, tail = [s["abi"] for s in slots for _ in range(s.get("count", 1))], [], b""
    for kind, v in zip(kinds, values, strict=True):
        text = spelled(v) if kind == "string" else b""
        heads.append(32*len(kinds)+len(tail) if kind == "string" else v % 2**256)
        tail += len(text).to_bytes(32, "big")+text+bytes(-len(text) % 32) if kind == "string" else b""
    return b"".join(h.to_bytes(32, "big") for h in heads)+tail


def refusal(spec, why):
    """The bytes that a contract returns when it fails for this reason."""
    if str(ROOT) not in sys.path:
        sys.path.append(str(ROOT))
    from backend.core import interp
    from backend.core.evm import selector
    if why is None or why[0] == "invalid":
        return b""
    if why[0] == "text":
        return interp.reason(why[1])
    if why[0] == "passed":
        return bytes.fromhex(why[1])
    e = next(e for e in spec["errors"] if e["name"] == why[1])
    return selector(e["signature"]).to_bytes(4, "big")+words_of(e["inputs"], why[2])


class Stuck(Exception):
    """The specification itself is wrong."""


class Undetermined(Stuck):
    """No sum among the invariants has only one value for a field."""


def load(file):
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", file],
                         cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stderr)
    return {**json.loads(run.stdout), "file": file}


def load_version(file):
    """A specification with who may upgrade it and what its own upgrade does to the old state."""
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", "--version", file],
                         cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stderr)
    v = json.loads(run.stdout)
    return {**v["spec"], "upgradeable": v["upgradeable"], "upgrade": v["upgrade"]}


def bound(ty):
    if isinstance(ty, str):
        return {"uint": None, "address": 2**160, "bool": 2, "bytes32": 2**256}[ty]
    return {"word": lambda n: 2**n, "index": lambda n: n, "text": lambda n: None}[ty[0]](ty[1])


def wire(slot):
    abi = slot["abi"].split("[")[0]
    if abi.startswith("uint"):
        return 2 ** int(abi[4:])
    if abi.startswith("int"):
        return 2 ** (int(abi[3:]) - 1)
    if abi.startswith("bytes"):
        return 2 ** (8*int(abi[5:]))
    return {"address": 2**160, "bool": 2}.get(abi)


def accepts(slots, values):
    flat = [s for s in slots for _ in range(s.get("count", 1))]
    return len(flat) == len(values) and all(
        (b is None or v < b) for s, v in zip(flat, values) for b in (wire(s), bound(s["type"])))


class Contract:
    def __init__(self, spec):
        self.spec, self.state = spec, {}
        self.types = {t["name"]: t["value"] for t in spec["tables"]}
        self.running = False  # During a call: the state and the methods of the open window, or None.


class World:
    records = None  # A list collects every run.
    solution = None  # Values for the unknown fields. Every rule is still checked.

    def __init__(self, time=10**9):
        self.at, self.ether, self.time, self.logs = {}, {}, time, []
        self.plans = {}
        self.next = 10**6

    def install(self, spec, state=None):
        self.next += 1
        self.at[self.next] = Contract(spec)
        for (table, *keys), v in (state or {}).items():
            self.at[self.next].state[table, tuple(keys)] = v
        return self.next

    def deploy(self, spec, sender, *args, value=0):
        address = self.install(spec)
        self.enter(sender, address, spec["constructor"], args, value, first=True)
        return address

    def call(self, sender, address, name, *args, value=0):
        """A transaction: everything is undone when it fails."""
        saved = {a: (dict(c.state), c.running) for a, c in self.at.items()}, dict(self.ether), len(self.logs)
        try:
            return self.message(sender, address, name, args, value)
        except Revert:
            for a in list(self.at):
                if a in saved[0]:
                    self.at[a].state, self.at[a].running = saved[0][a]
                else:
                    del self.at[a]
            self.ether = saved[1]
            del self.logs[saved[2]:]
            raise

    def message(self, sender, address, name, args, value):
        target = self.at.get(address)
        if target is None:
            raise Revert(f"no code at {address}")
        if name == "receive":
            method, entry = target.spec["receive"], ["plain"]
        else:
            method = next((m for m in target.spec["methods"] if name in (m["name"], m["signature"])), None)
            entry = ["method", method["signature"] if method else name, list(args)]
            if not method and target.spec.get("any"):
                method, entry, args = target.spec["receive"], ["plain"], []
        door = ["enter", entry]
        if target.running is not False:
            window = target.running and [rows(target.running[0]), target.running[1]]
            door = ["reenter", window, entry]
            if not (window and method and method["name"] in window[1]):
                method = None
        return self.enter(sender, address, method, args, value, door=door)

    def upgrade(self, sender, address, spec):
        """Replaces the code by a version that says what the old state becomes, as in Upgrade.lean."""
        old, new = self.at[address], Contract(spec)
        run, allowed = Run(self, old, sender, address, 0), old.spec.get("upgradeable")
        if old.running is not False or not allowed or run.eval(allowed["who"], []) != sender:
            raise Revert("may not upgrade")
        try:
            for row in spec["upgrade"]["fields"]:
                if "table" in row:
                    new.state |= {(row["field"], keys): v for (t, keys), v in old.state.items() if t == row["table"]}
                else:
                    new.state[row["field"], ()] = run.eval(row["value"], [])
            check = Run(self, new, sender, address, 0)
            check.name = "upgrade"
            check.commit(True)
        except Revert as e:
            raise Stuck(f"the upgrade fails: {e}")
        self.at[address] = new

    def pay(self, sender, to, value):
        if self.ether.get(sender, 0) < value:
            raise Revert("too little ether")
        self.ether[sender] = self.ether.get(sender, 0) - value
        self.ether[to] = self.ether.get(to, 0) + value

    def enter(self, sender, address, method, args, value, first=False, door=None):
        contract = self.at[address]
        self.pay(sender, address, value)
        run = Run(self, contract, sender, address, value)
        # A compiler test can export a specification without a file.
        record = {"spec": contract.spec.get("file"),
                  "door": door or ["create", list(args)], "ctx": run.ctx, "state": [] if first else rows(contract.state),
                  "choices": run.choices, "calls": run.calls}
        try:
            result = run.method(method, list(args), first)
            record["result"] = ["done", rows(contract.state), run.values, [[e, list(vs)] for _, e, *vs in run.logs]]
            return result
        except Revert as e:
            record["result"] = ["fail", e.why]
            e.spec = contract.spec
            raise
        finally:
            if self.records is not None and "result" in record:
                self.records.append(record)


def rows(state):
    return [[table, list(keys), v] for (table, keys), v in state.items() if v]


class Run:
    largest = 2**512  # No choice looks for a number above this one.

    def __init__(self, world, contract, sender, me, value):
        self.w, self.c = world, contract
        self.choices, self.calls, self.values = [], [], []
        self.state = dict(contract.state)
        self.updates, self.logs, self.told = [], [], 0
        # The statement that runs, its line, its variables and the branches on the way. A return has the line of the
        # statement before it, or of the method. `wrote` has all four for each update, the last ones for those that are not booked yet.
        self.at, self.line, self.env, self.path, self.wrote = None, 0, [], (), []
        self.ctx = {"sender": sender, "self": me, "value": value, "balance": world.ether.get(me, 0), "time": world.time}

    def eval(self, e, env, state=None):
        state = self.state if state is None else state
        if isinstance(e, int):
            return e
        op, *xs = e
        if op == "var":
            return env[xs[0]]
        if op == "ctx":
            return self.ctx[xs[0]]
        if op == "read":
            return state.get((xs[0], tuple(self.eval(k, env, state) for k in xs[1])), 0)
        if op == "ite":
            return self.eval(xs[1] if self.eval(xs[0], env, state) else xs[2], env, state)
        a, b = (self.eval(x, env, state) for x in xs)
        if (op == "sub" and a < b) or (op in ("div", "mod") and b == 0):
            raise Revert(f"undefined {op}")
        return int({"add": lambda: a + b, "sub": lambda: a - b, "mul": lambda: a * b, "div": lambda: a // b,
                    "mod": lambda: a % b, "pow": lambda: a**b, "eq": lambda: a == b, "lt": lambda: a < b,
                    "le": lambda: a <= b}[op]())

    def choose(self, how, test, env):
        try:
            n = self.only(test, env) if how == "only" else self.extreme(how, test, env)
        except Revert:
            self.choices.append(None)
            raise
        self.choices.append(n)
        return n

    def only(self, test, env):
        """The solution of an equation whose sides cross once."""
        assert test[0] == "eq", "not an equation"
        gap = lambda n: self.eval(test[1], env + [n]) - self.eval(test[2], env + [n])
        lo, hi, start = 0, 1, gap(0)
        while start * gap(hi) > 0:
            lo, hi = hi, 2 * hi
            if hi > 2**512:
                raise Revert("no solution")
        for n in (lo, hi):
            if gap(n) == 0:
                return n
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if gap(mid) == 0:
                return mid
            lo, hi = (mid, hi) if start * gap(mid) > 0 else (lo, mid)
        raise Revert("no solution")

    def extreme(self, how, test, env):
        def truth(n):
            try:
                return self.eval(test, env + [n]) == 1
            except Revert:
                return None

        def holds(n):
            return truth(n) or False
        want = how == "least"
        if holds(0) == want:
            if want:
                return 0
            raise Revert("no solution")
        lo, hi = 0, 1
        while holds(hi) != want:
            if want and truth(lo) is not None and truth(hi) is None:
                # As in `held - n <= 5`, which has no value above `held`. The last number with a value has to decide.
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    lo, hi = (mid, hi) if truth(mid) is not None else (lo, mid)
                if not holds(lo):
                    raise Revert("no solution")
                lo, hi = 0, lo
                break
            lo, hi = hi, 2 * hi
            if hi > self.largest:
                raise Revert("no solution")
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if holds(mid) == want else (mid, hi)
        return hi if want else lo

    def method(self, m, args, first):
        if m is None:
            raise Revert("no such method or reentry")
        self.name, self.view = m["name"], m["view"]
        if not accepts(m["inputs"], args) or (self.ctx["value"] and not m["payable"]):
            raise Revert("bad call")
        self.line = m.get("line", 0)
        done, values, _ = self.body(m["body"], args)
        values = values if done else []
        if not accepts(m["outputs"], values):
            # If the changes cannot be booked either, they are the reason (`ending` in Explained.lean).
            try:
                self.commit(first)
            except Stuck:
                pass
            raise Revert("result too large")
        self.commit(first)
        self.tell()
        self.values = values
        return values[0] if len(values) == 1 else tuple(values)

    def body(self, steps, env, path=()):
        env, line = list(env), self.line
        for s in steps:
            op, ev = s["op"], lambda e: self.eval(e, env)
            self.at, self.line, self.env, self.path = s, (line := s.get("line", line)), env, path
            if op == "bind":
                env.append(ev(s["value"]))
            elif op == "choose":
                env.append(self.choose(s["choice"], s["test"], env))
            elif op == "require":
                if not ev(s["test"]):
                    raise Revert(f"line {s['line']}: {s['why'][-1 if s['why'][0] == 'invalid' else 1] if s['why'] else 'require'}", self.why(s["why"], ev))
            elif op == "write":
                how, x = s["change"]
                self.updates.append((s["table"], tuple(map(ev, s["keys"])), how, x if how == "solve" else ev(x)))
                self.wrote.append((s, line, env, path))
            elif op == "emit":
                values = list(map(ev, s["args"]))
                decl = next(e for e in self.c.spec["events"] if e["name"] == s["event"])
                if not accepts(decl["inputs"], values):
                    raise Revert("event value too large")
                self.logs.append((self.ctx["self"], s["event"], *values))
            elif op == "return":
                return True, list(map(ev, s["values"])), env
            elif op == "branch":
                yes = bool(ev(s["test"]))
                done, values, _ = self.body(s["yes" if yes else "no"], env, (*path, [s["test"], yes]))
                if done:
                    return done, values, env
            elif op == "inline":
                _, values, _ = self.body(s["body"], list(map(ev, s["args"])), path)
                env += values
            else:
                env += self.outside(s, ev)
        return False, [], env

    def why(self, why, ev):
        if why is None or why[0] in ("invalid", "text"):
            return why
        if why[0] == "passed":
            return ["passed", ""]   # `outside` puts the bytes there
        try:
            values = list(map(ev, why[2]))
        except Revert:
            return None
        decl = next(e for e in self.c.spec["errors"] if e["name"] == why[1])
        return ["error", why[1], values] if accepts(decl["inputs"], values) else None

    def tell(self):
        """The events so far stand before those of the contract that is called next, as in the text. The theorem fixes only
        the order of a contract's own events."""
        self.w.logs += self.logs[self.told:]
        self.told = len(self.logs)

    def outside(self, s, ev):
        op, me, value = s["op"], self.ctx["self"], ev(s["value"])
        target = ev(s["target"]) if "target" in s else None
        args = list(map(ev, s.get("args", [])))
        inputs = s["method"]["inputs"] if op == "call" else s.get("inputs", [])
        if not accepts(inputs, args) or value >= 2**256:
            raise Revert("argument too large")
        # A call that fails undoes what happened in it, so the reason reads the same values as the arguments.
        why = self.why(s.get("why"), ev)
        window = None
        if s.get("during"):
            self.commit(False)
            self.updates, window = [], (dict(self.c.state), s["during"])
        call = {"request": {"send": ["send", target, value] + ([s["gas"]] if "gas" in s else []), "create": ["create", s.get("contract"), args, value],
                            "call": ["call", target, value, s.get("method"), s.get("trust"), args]}[op],
                "window": window and [rows(window[0]), window[1]], "reply": None}
        self.calls.append(call)
        self.tell()
        before = self.c.running
        # A view changes nothing, so it closes nothing. The contract still answers other views, its own calls too.
        if not self.view:
            self.c.running = window
        try:
            if op == "send":
                if target in self.w.at:
                    self.w.message(me, target, "receive", [], value)
                else:
                    self.w.pay(me, target, value)
                out = []
            elif op == "create":
                out = [self.w.deploy(self.w.plans[s["contract"]], me, *args, value=value)]
            else:
                out = self.w.message(me, target, s["method"]["signature"], args, value)
                out = list(out) if isinstance(out, tuple) else [out]
            call["reply"] = out
        except Revert as e:
            # What the other contract says is passed on only by `else its reason`.
            if why and why[0] == "passed":
                call["reply"] = refusal(e.spec, e.why).hex()
                why = ["passed", call["reply"]]
            raise Revert(str(e), why)
        finally:
            self.c.running = before
            if window:
                self.state = dict(self.c.state)
            call["store"] = rows(self.state)
        if op == "call" and not accepts(s["method"]["outputs"], out):
            raise Revert("malformed answer", why)
        return out

    def check(self, state, first, rules=None):
        """The types and the invariants after a commit, or only some rules."""
        rules = [i["rule"] for i in self.c.spec["invariants"]] if rules is None else rules
        for (table, _), v in state.items():
            top = bound(self.c.types[table])
            if top is not None and v >= top:
                raise Revert(f"{table} leaves its type")
        for r in rules:
            if r[0] == "holds" and self.eval(r[1], [], state) != 1:
                raise Stuck(f"{self.name} breaks {r}")
            if r[0] in ("sum", "adds") and any(self.gaps(r, state)):
                raise Stuck(f"{self.name} breaks the sum {r[1:]}")
            if r[0] == "every":
                for keys in self.objects(r[1], state):
                    if self.eval(r[2], keys, state) != 1:
                        raise Stuck(f"{self.name} breaks {r} for {keys}")
            if r[0] == "grows" and not first:
                (n, d), (n2, d2) = ([self.eval(e, [], s) for e in r[1:]] for s in (self.state, state))
                if n * d2 > n2 * d:
                    raise Stuck(f"{self.name} lowers {r}")
            assert r[0] in ("holds", "sum", "adds", "every", "grows"), "rule is not supported"

    def objects(self, types, state):
        """Keys of these types: all numbers that occur in the state, and one that does not."""
        seen = {k for (_, keys) in state for k in keys}
        seen = sorted(seen) + [next(k for k in itertools.count() if k not in seen)]
        return map(list, itertools.product(*([k for k in seen if (b := bound(t)) is None or k < b] for t in types)))

    def gaps(self, rule, state):
        """What the total of a sum has above its parts, for each object of the outer keys. The reader has made sure that a
        record without any value adds nothing, so the others are all."""
        if rule[0] == "sum":
            yield self.eval(rule[2], [], state) - sum(v for (name, _), v in state.items() if name == rule[1])
            return
        _, outer, keys, part, total = rule
        for ks in self.objects(outer, state):
            yield self.eval(total, ks, state) - sum(self.eval(part, ks + k, state) for k in self.objects(keys, state))

    def unknown(self, state, place, least, choice):
        """The value that the invariants leave for a field. The other fields have theirs already."""
        speaks = lambda x: x == place[0] or isinstance(x, list) and any(map(speaks, x))
        rules = [r for i in self.c.spec["invariants"] if (r := i["rule"])[0] in ("sum", "adds") and speaks(r)]
        # Each sum is linear in the field, so two values of it are enough to find the right one.
        for a, b in ((a, b) for r in rules for a, b in zip(*(self.gaps(r, state | {place: v}) for v in (0, 1)))):
            if a != b and a % (a - b) == 0:
                return a // (a - b)
        raise Undetermined(f"{self.name}: no sum determines {place}")

    def commit(self, first):
        places = {}
        for table, keys, how, x in self.updates:
            places.setdefault((table, keys), []).append((how, x))
        state, unknown = dict(self.state), []
        for place, ds in places.items():
            kinds = [h for h, _ in ds]
            if "set" in kinds and len(ds) != 1:
                raise Stuck(f"{self.name}: two updates of {place}")
            total = {h: sum(x for k, x in ds if k == h) for h in ("add", "sub")}
            if total["sub"] > self.state.get(place, 0):
                raise Revert(f"uncovered debit of {place}")
            if "solve" in kinds:
                [choice] = [x for k, x in ds if k == "solve"]
                unknown.append((place, total["add"], choice))
                state[place] = 0
            else:
                state[place] = ds[0][1] if kinds == ["set"] else self.state.get(place, 0) - total["sub"] + total["add"]
        if unknown and self.w.solution is not None:
            for place, least, _ in unknown:
                state[place] = self.w.solution[place]
                if state[place] < least:
                    raise Revert("an unknown field gets less than its credits")
        elif unknown:
            [(place, least, choice)] = unknown
            state[place] = self.unknown(state, place, least, choice)
            if state[place] < least:
                raise Revert("no value satisfies the invariants")
        if not self.updates and not first:
            return
        self.check(state, first)
        if self.w.solution is not None:
            # The best value of a condition that is monotone: the next one breaks it.
            for place, least, choice in unknown:
                step = {"only": 0, "least": -1, "greatest": 1}[choice]
                if step and state[place] + step >= least:
                    try:
                        self.check({**state, place: state[place] + step}, first)
                    except (Revert, Stuck):
                        continue
                    raise Revert(f"{place} is not the {choice}")
        self.c.state = state
