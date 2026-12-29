"""Reference interpreter for the IR over a small world of contracts.

Storage is indexed by logical keys. Gas is not modelled. A reply word beyond
the returned data is poison: using it is an error in the IR program.
"""
from copy import copy
from dataclasses import dataclass, field

from . import ir
from .evm import MAX, WORD, keccak, selector, topic

LIMIT = 200_000
SELECTOR_ERROR = selector("Error(string)")


class Poison:
    pass


class Halt(Exception):
    def __init__(self, ok, data=b""):
        self.ok, self.data = ok, data


class Broken(Exception):
    """The program itself is wrong, for example it reads a missing reply."""


@dataclass
class Account:
    program: ir.Program = None
    storage: dict = field(default_factory=dict)
    transient: dict = field(default_factory=dict)
    balance: int = 0
    nonce: int = 0


def words(data):
    return [int.from_bytes(data[i:i+32].ljust(32, b"\0"), "big") for i in range(0, len(data), 32)]


def encode(*xs):
    return b"".join(x.to_bytes(32, "big") for x in xs)


def reason(text):
    raw = text.encode()
    return SELECTOR_ERROR.to_bytes(4, "big") + encode(32, len(raw)) + raw + bytes(-len(raw) % 32)


def signed(x):
    return x - WORD if x >> 255 else x


def arithmetic(op, a):
    x, y, z = (*a, 0, 0, 0)[:3]
    match op:
        case "copy": return x
        case "add": return (x+y) % WORD
        case "sub": return (x-y) % WORD
        case "mul": return x*y % WORD
        case "div": return x//y if y else 0
        case "mod": return x % y if y else 0
        case "addmod": return (x+y) % z if z else 0
        case "mulmod": return x*y % z if z else 0
        case "mulhi": return x*y >> 256
        case "divwide":
            if x >= z:
                raise Broken("divwide quotient exceeds a word")
            return ((x << 256) + y) // z
        case "muldiv":
            if not z or x*y//z >= WORD:
                raise Broken("muldiv quotient exceeds a word")
            return x*y // z
        case "lt": return int(x < y)
        case "gt": return int(x > y)
        case "le": return int(x <= y)
        case "ge": return int(x >= y)
        case "eq": return int(x == y)
        case "ne": return int(x != y)
        case "slt": return int(signed(x) < signed(y))
        case "sgt": return int(signed(x) > signed(y))
        case "iszero": return int(x == 0)
        case "and": return x & y
        case "or": return x | y
        case "xor": return x ^ y
        case "not": return MAX - x
        case "shl": return (y << x) % WORD if x < 256 else 0
        case "shr": return y >> x if x < 256 else 0
        case "byte": return (y >> 8*(31-x)) & 255 if x < 32 else 0
    raise Broken(f"no semantics for {op}")


def create_address(sender, nonce):
    body = nonce.to_bytes((nonce.bit_length()+7)//8, "big")
    body = body if nonce and nonce < 128 else bytes([0x80+len(body)]) + body
    payload = b"\x94" + sender.to_bytes(20, "big") + body
    return int.from_bytes(keccak(bytes([0xc0+len(payload)]) + payload)[12:], "big")


class World:
    def __init__(self, timestamp=1):
        self.accounts, self.logs, self.timestamp = {}, [], timestamp
        self.library = {}       # programs available to `create`

    def at(self, a):
        return self.accounts.setdefault(a, Account())

    def snapshot(self):
        saved = {}
        for a, x in self.accounts.items():
            saved[a] = y = copy(x)
            y.storage, y.transient = dict(x.storage), dict(x.transient)
        return saved, list(self.logs)

    def restore(self, saved):
        self.accounts, self.logs = saved

    def transact(self, sender, to, data, value=0):
        for x in self.accounts.values():
            x.transient = {}
        return self.message(sender, to, data, value, False)

    def message(self, sender, to, data, value=0, static=False):
        saved = self.snapshot()
        if self.at(sender).balance < value:
            return False, b""
        self.at(sender).balance -= value
        self.at(to).balance += value
        program = self.at(to).program
        if program is None:
            return True, b""
        ok, out = self.guarded(lambda: self.dispatch(program, sender, to, data, value, static))
        if not ok:
            self.restore(saved)
        return ok, out

    def guarded(self, run):
        try:
            run()
        except Halt as h:
            return h.ok, h.data
        raise Broken("execution fell off the end")

    def dispatch(self, p, sender, to, data, value, static):
        if not data and p.receive:
            Frame(self, p, p.receive, sender, to, value, static, []).run()
        tag = int.from_bytes(data[:4], "big") if len(data) >= 4 else None
        m = next((m for m in p.methods if m.selector == tag), None)
        if m is None or (value and m.mutability != "payable"):
            raise Halt(False)
        types = m.words()
        args = words(data[4:4+32*len(types)])
        if len(data) < 4+32*len(types) or not all(ir.valid_word(t, x) for (t, _), x in zip(types, args)):
            raise Halt(False)
        Frame(self, p, m, sender, to, value, static, args, data[4:]).run()

    def deploy(self, sender, program, args=(), value=0):
        """Returns (address or 0, revert data)."""
        who = self.at(sender)
        if who.balance < value:
            return 0, b""
        a = create_address(sender, who.nonce)
        who.nonce += 1
        saved = self.snapshot()
        m = program.constructor or ir.Method("constructor", body=[ir.Node("return")])
        self.at(sender).balance -= value
        x = self.at(a)
        x.program, x.nonce, x.storage = None, 1, {}
        x.balance += value

        def run():
            if value and m.mutability != "payable":
                raise Halt(False)
            if len(args) < len(m.words()) or not all(ir.valid_word(t, v) for (t, _), v in zip(m.words(), args)):
                raise Halt(False)
            Frame(self, program, m, sender, a, value, False, list(args), encode(*args)).run()
        ok, data = self.guarded(run)
        if not ok:
            self.restore(saved)
            return 0, data
        self.at(a).program = program
        return a, b""


class Signal(Exception):
    def __init__(self, op, values):
        self.op, self.values = op, values


class Frame:
    def __init__(self, world, program, method, sender, me, value, static, args, data=b""):
        self.data = data        # all encoded arguments
        self.w, self.p, self.m = world, program, method
        self.sender, self.me, self.value, self.static = sender, me, value, static
        self.env = {n: x for (_, n), x in zip(method.words(), args)}
        self.arrays, self.steps, self.iterations = {}, 0, {}
        self.internal = False

    def run(self):
        self.block(self.m.body, self.env, self.arrays)

    def get(self, env, a):
        x = a if isinstance(a, int) else env[a]
        if x is Poison:
            raise Broken(f"reply word {a} was not returned")
        return x

    def block(self, nodes, env, arrays):
        for n in nodes:
            if n.op == "note":
                continue
            self.steps += 1
            if self.steps > LIMIT:
                raise Broken("step limit")
            out = self.node(n, env, arrays)
            for name, x in zip(n.out, out):
                env[name] = x

    def node(self, n, env, arrays):
        w, op = self.w, n.op
        # A shared block can take the reply length and a missing word, then
        # revert on the length. Passing a value through a stack jump does
        # not inspect it. Check it on use, including external RETURN.
        if op == "yield" or (op == "return" and self.internal):
            raise Signal(op, [env[a] if isinstance(a, str) else a for a in n.args])
        a = ([env[x] if isinstance(x, str) else x for x in n.args] if op == "invoke"
             else [self.get(env, x) for x in n.args])
        if op in ir.PURE:
            return [arithmetic(op, a)]
        if op in ("break", "continue"):
            raise Signal(op, a)
        account = w.at(self.me)
        match op:
            case "caller": return [self.sender]
            case "callvalue": return [self.value]
            case "self": return [self.me]
            case "timestamp": return [w.timestamp]
            case "selfbalance": return [account.balance]
            case "balance": return [w.at(a[0] % 2**160).balance]
            case "argsize": return [len(self.data)]
            case "argword": return [int.from_bytes(self.data[a[0]:a[0]+32].ljust(32, b"\0"), "big")]
            case "extcodesize": return [int(w.at(a[0] % 2**160).program is not None)]
            case "sload" | "tload":
                table = account.storage if op == "sload" else account.transient
                return [table.get((n.attrs["family"], tuple(a), n.attrs.get("field", "")), 0)]
            case "sstore" | "tstore":
                if self.static:
                    raise Halt(False)
                f = self.p.families[n.attrs["family"]]
                name = n.attrs.get("field", "")
                if a[-1] >> dict(f.fields)[name]:
                    raise Broken(f"value does not fit {f.name}.{name}")
                table = account.storage if op == "sstore" else account.transient
                table[(f.name, tuple(a[:-1]), name)] = a[-1]
                return []
            case "array":
                arrays[n.attrs["array"]] = [0]*n.attrs["size"]
                return []
            case "aload" | "astore":
                xs = arrays[n.attrs["array"]]
                if a[0] >= len(xs):
                    raise Broken(f"index {a[0]} outside {n.attrs['array']}")
                if op == "aload":
                    return [xs[a[0]]]
                xs[a[0]] = a[1]
                return []
            case "log":
                if self.static:
                    raise Halt(False)
                e = self.p.events[n.attrs["event"]]
                topics = [e.topic] + [x for x, i in zip(a, e.flags) if i]
                w.logs.append((self.me, tuple(topics), encode(*(x for x, i in zip(a, e.flags) if not i))))
                return []
            case "return":
                raise Halt(True, encode(*a))
            case "returndata":
                raise Halt(True, bytes.fromhex(n.attrs["data"]))
            case "revert":
                if "reason" in n.attrs:
                    raise Halt(False, reason(n.attrs["reason"]))
                if n.attrs.get("error"):
                    types = ",".join(self.p.errors[n.attrs["error"]])
                    tag = selector(f"{n.attrs['error']}({types})")
                    raise Halt(False, tag.to_bytes(4, "big") + encode(*a))
                raise Halt(False)
            case "if":
                # Names are unique, so branches can share the environment.
                try:
                    self.block(n.blocks[0 if a[0] else 1], env, dict(arrays))
                except Signal as s:
                    if s.op == "yield":
                        return s.values
                    raise
            case "loop":
                count = 0
                while True:
                    count += 1
                    key = id(n)
                    self.iterations[key] = max(self.iterations.get(key, 0), count)
                    env.update(zip(n.attrs["vars"], a))
                    try:
                        self.block(n.blocks[0], env, dict(arrays))
                    except Signal as s:
                        if s.op == "break":
                            return s.values
                        if s.op != "continue":
                            raise
                        a = s.values
            case "invoke":
                f = self.p.functions[n.attrs["function"]]
                inner = Frame(w, self.p, self.m, self.sender, self.me, self.value, self.static, (), self.data)
                inner.internal = True
                inner.env = dict(zip(f.params, a))
                inner.steps = self.steps
                try:
                    inner.block(f.body, inner.env, {})
                except Signal as s:
                    if s.op == "return":
                        return s.values
                    raise
                except Halt as h:
                    if h.ok:
                        return words(h.data)
                    raise
                finally:
                    self.steps = inner.steps
            case "call" | "staticcall":
                if self.static and a[1]:
                    raise Halt(False)
                sig = n.attrs["signature"]
                data = selector(sig).to_bytes(4, "big") + encode(*a[2:]) if sig else b""
                ok, reply = w.message(self.me, a[0] % 2**160, data, a[1], self.static or op == "staticcall")
                xs = words(reply)[:len(reply)//32]
                return [int(ok), len(reply), *(xs + [Poison]*len(n.out))][:len(n.out)]
            case "create":
                if self.static:
                    raise Halt(False)
                program = w.library[n.attrs["name"]]
                return [w.deploy(self.me, program, a[1:], a[0])[0]]
        raise Broken(f"no semantics for {op}")
