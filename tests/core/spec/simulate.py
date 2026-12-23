"""An interpreter for exported Core specifications, for tests only.
It follows Hence/Core/Spec/Meaning.lean by hand and is not derived from it.
Differences: a choice is found by bisection, so its condition has to be
monotone, and an unknown field is found from a `sum` invariant only."""
import json, subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


class Revert(Exception):
    """The transition fails."""


class Stuck(Exception):
    """The specification itself is wrong."""


def load(*files):
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/core_spec.lean", "--join", *files],
                         cwd=ROOT, capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stderr)
    return json.loads(run.stdout)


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
    return {"address": 2**160, "bool": 2, "bytes32": 2**256}.get(abi)


def accepts(slots, values):
    flat = [s for s in slots for _ in range(s.get("count", 1))]
    return len(flat) == len(values) and all(
        (b is None or v < b) for s, v in zip(flat, values) for b in (wire(s), bound(s["type"])))


class Contract:
    def __init__(self, spec):
        self.spec, self.state = spec, {}
        self.types = {t["name"]: t["value"] for t in spec["tables"]}
        self.running = False


class World:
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
        if target.running:
            raise Revert("reentry")
        if name == "receive":
            method = target.spec["receive"]
        else:
            method = next((m for m in target.spec["methods"] if name in (m["name"], m["signature"])), None)
        if method is None:
            raise Revert(f"no method {name}")
        return self.enter(sender, address, method, args, value)

    def pay(self, sender, to, value):
        if self.ether.get(sender, 0) < value:
            raise Revert("too little ether")
        self.ether[sender] = self.ether.get(sender, 0) - value
        self.ether[to] = self.ether.get(to, 0) + value

    def enter(self, sender, address, method, args, value, first=False):
        contract = self.at[address]
        if not accepts(method["inputs"], args) or (value and not method["payable"]):
            raise Revert("bad call")
        self.pay(sender, address, value)
        return Run(self, contract, sender, address, value).method(method, list(args), first)


class Run:
    def __init__(self, world, contract, sender, me, value):
        self.w, self.c = world, contract
        self.state = dict(contract.state)
        self.updates, self.logs = [], []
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
        def holds(n):
            try:
                return self.eval(test, env + [n]) == 1
            except Revert:
                return False
        limit = 2**512
        want = how == "least"
        if holds(0) == want:
            if want:
                return 0
            raise Revert("no solution")
        lo, hi = 0, 1
        while holds(hi) != want:
            lo, hi = hi, 2 * hi
            if hi > limit:
                raise Revert("no solution")
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if holds(mid) == want else (mid, hi)
        return hi if want else lo

    def method(self, m, args, first):
        self.name = m["name"]
        done, values, _ = self.body(m["body"], args)
        values = values if done else []
        if not accepts(m["outputs"], values):
            raise Revert("result too large")
        self.commit(first)
        self.w.logs += self.logs
        return values[0] if len(values) == 1 else tuple(values)

    def body(self, steps, env):
        env = list(env)
        for s in steps:
            op, ev = s["op"], lambda e: self.eval(e, env)
            if op == "bind":
                env.append(ev(s["value"]))
            elif op == "choose":
                env.append(self.choose(s["choice"], s["test"], env))
            elif op == "require":
                if not ev(s["test"]):
                    raise Revert(f"line {s['line']}: {s['why'][1] if s['why'] else 'require'}")
            elif op == "write":
                how, x = s["change"]
                self.updates.append((s["table"], tuple(map(ev, s["keys"])), how, x if how == "solve" else ev(x)))
            elif op == "emit":
                values = list(map(ev, s["args"]))
                decl = next(e for e in self.c.spec["events"] if e["name"] == s["event"])
                if not accepts(decl["inputs"], values):
                    raise Revert("event value too large")
                self.logs.append((self.ctx["self"], s["event"], *values))
            elif op == "return":
                return True, list(map(ev, s["values"])), env
            elif op == "branch":
                done, values, _ = self.body(s["yes"] if ev(s["test"]) else s["no"], env)
                if done:
                    return done, values, env
            elif op == "inline":
                _, values, _ = self.body(s["body"], list(map(ev, s["args"])))
                env += values
            else:
                env += self.outside(s, ev)
        return False, [], env

    def outside(self, s, ev):
        me, value = self.ctx["self"], ev(s["value"])
        assert not s.get("during"), "windows are not supported"
        self.c.running = True
        try:
            if s["op"] == "send":
                to = ev(s["target"])
                if to in self.w.at:
                    self.w.message(me, to, "receive", [], value)
                else:
                    self.w.pay(me, to, value)
                return []
            if s["op"] == "create":
                args = list(map(ev, s["args"]))
                return [self.w.deploy(self.w.plans[s["contract"]], me, *args, value=value)]
            m, args = s["method"], list(map(ev, s["args"]))
            if not accepts(m["inputs"], args):
                raise Revert("argument too large")
            out = self.w.message(me, ev(s["target"]), m["signature"], args, value)
            out = list(out) if isinstance(out, tuple) else [out]
            if not accepts(m["outputs"], out):
                raise Revert("malformed answer")
            return out
        finally:
            self.c.running = False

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
                unknown.append((place, total["add"]))
                state[place] = 0
            else:
                state[place] = ds[0][1] if kinds == ["set"] else self.state.get(place, 0) - total["sub"] + total["add"]
        rules = [i["rule"] for i in self.c.spec["invariants"]]
        table_sum = lambda t: sum(v for (name, _), v in state.items() if name == t)
        if unknown:
            [(place, least)] = unknown
            [rule] = [r for r in rules if r[0] == "sum" and r[1] == place[0]]
            state[place] = self.eval(rule[2], [], state) - table_sum(place[0])
            if state[place] < least:
                raise Revert("no value satisfies the invariants")
        for (table, _), v in state.items():
            top = bound(self.c.types[table])
            if top is not None and v >= top:
                raise Revert(f"{table} leaves its type")
        if not self.updates and not first:
            return
        for r in rules:
            if r[0] == "holds" and self.eval(r[1], [], state) != 1:
                raise Stuck(f"{self.name} breaks {r}")
            if r[0] == "sum" and table_sum(r[1]) != self.eval(r[2], [], state):
                raise Stuck(f"{self.name} breaks the sum of {r[1]}")
            assert r[0] in ("holds", "sum"), "rule is not supported"
        self.c.state = state
