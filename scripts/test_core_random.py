#!/usr/bin/env python3
"""Random IR programs: bytecode on Anvil against the IR interpreter.

Programs mix arithmetic, nested conditionals, loops, arrays, packed records,
transient cells, events and typed errors. `--seed N` reruns one program.
Every call has exactly the gas that the compiler promises. The test also fails if it says too little, because most calls
revert or have no promise, or if the promises are far above what the calls need.
"""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from backend.core import chain, codegen, ir
from backend.core.evm import MAX

TYPES = ["uint256", "uint256", "address", "uint128", "bool", "int128", "bytes4"]
BINARY = ["add", "sub", "mul", "div", "mod", "lt", "gt", "le", "ge", "eq", "ne", "and", "or", "xor",
          "slt", "sgt", "mulhi", "byte"]

# The least part of the calls that has to succeed, and of the promised gas that successful calls have to use.
SUCCEED, USED = .4, .15


class Maker:
    """`pressure` keeps many values alive to the end, which forces spills."""
    def __init__(self, seed, pressure=False):
        self.r, self.n, self.lines, self.pressure = random.Random(seed), 0, [], pressure

    def name(self, base="x"):
        self.n += 1
        return f"{base}{self.n}"

    def emit(self, depth, text):
        self.lines.append("  "*depth + text)

    def constant(self):
        return str(self.r.choice([0, 1, 2, 3, 31, 32, 255, 1000, 2**128, 2**255, MAX, MAX-1, self.r.randrange(2**64)]))

    def atom(self, scope):
        return self.r.choice(scope) if scope and self.r.random() < .8 else self.constant()

    def program(self):
        r = self.r
        self.emit(0, "contract Random")
        self.families = {}
        for i in range(r.randrange(2, 6)):
            keys = [r.choice(["address", "uint256", "uint8"]) for _ in range(r.choice([0, 0, 1, 1, 2, 3]))]
            fields = [("", 256)] if r.random() < .6 else [
                (f"f{k}", r.choice([8, 64, 128, 160, 256])) for k in range(r.randrange(1, 5))]
            kind = "transient" if r.random() < .15 else "storage"
            self.families[f"s{i}"] = keys, fields, kind
            text = f"{kind} s{i}({', '.join(keys)})"
            if fields[0][0]:
                text += " { " + ", ".join(f"{n}: {b}" for n, b in fields) + " }"
            self.emit(0, text)
        self.events = []
        for i in range(2):
            types = [r.choice(["uint256", "address", "bool"]) for _ in range(r.randrange(0, 5))]
            marks, left = [], 3
            for _ in types:
                marks.append(left > 0 and r.random() < .4)
                left -= marks[-1]
            self.events.append(types)
            self.emit(0, f"event E{i}({', '.join(('indexed ' if m else '')+t for t, m in zip(types, marks))})")
        self.emit(0, "event Sum(uint256)")
        self.emit(0, "error Bad(uint256, uint256)")
        self.emit(0, "error Plain()")
        self.emit(0, "function mix(a, b) -> 2 {\n  c = add a b\n  if (lt c a) {\n    return b a\n  }\n  d = mul c b\n  return d c\n}")
        self.functions = {"mix": (2, 2)}
        for i in range(r.choice([0, 1, 1, 2, 3])):
            self.function(i)
        for i in range(r.randrange(2, 5)):
            self.method(i)
        return "\n".join(self.lines) + "\n"

    def function(self, i):
        """Compiled once and called with a return address if it is used twice."""
        r = self.r
        name, params = f"f{i}", [self.name("a") for _ in range(r.choice([0, 1, 2, 3, 5, 9, 13]))]
        results = r.randrange(0, 5)
        self.emit(0, f"shared function {name}({', '.join(params)}) -> {results} {{")
        self.arrays, self.loops = [], 0

        def end(depth, scope):
            if r.random() < .3:
                self.emit(depth, f"if {self.atom(scope)} {{")
                self.emit(depth+1, "return " + " ".join(self.atom(scope) for _ in range(results)))
                self.emit(depth, "}")
            self.emit(depth, "return " + " ".join(r.choice(["0", self.atom(scope)]) for _ in range(results)))
        self.block(1, params, r.randrange(1, 10), 1, end)
        self.emit(0, "}")
        self.functions[name] = len(params), results

    def method(self, i):
        r = self.r
        params = [(r.choice(TYPES), self.name("a")) for _ in range(r.randrange(0, 5))]
        self.results = r.randrange(0, 4)
        view = " payable" if r.random() < .2 else ""
        rets = f" returns ({', '.join(['uint256']*self.results)})" if self.results else ""
        self.emit(0, f"method m{i}({', '.join(f'{t} {n}' for t, n in params)}){view}{rets} {{")
        self.arrays = []
        for _ in range(r.randrange(0, 2)):
            a, size = self.name("arr"), r.randrange(1, 5)
            self.emit(1, f"array {a}[{size}]")
            self.arrays.append((a, size))
        self.loops = 0
        scope = [n for _, n in params]
        kept = []
        # Every program calls each function with results that matter.
        for f, (count, results) in list(self.functions.items())[1:]:
            xs = [self.name() for _ in range(results)]
            self.emit(1, f"log Sum({self.atom(scope)})")
            self.emit(1, (f"({', '.join(xs)}) = " if xs else "") +
                      f"invoke {f}({', '.join(self.atom(scope) for _ in range(count))})")
            for x in xs:
                self.emit(1, f"log Sum({x})")
            scope += xs
        if self.pressure:
            for _ in range(r.randrange(12, 24)):
                x = self.name("p")
                self.emit(1, f"{x} = mulhi (add {self.atom(scope)} {r.randrange(9)}) {self.atom(scope)}" if r.random() < .5
                          else f"{x} = xor (timestamp) {self.n}")
                scope.append(x)
                kept.append(x)
            r.shuffle(kept)

        def end(depth, scope):
            if kept:
                total = kept[0]
                for x in kept[1:]:
                    new = self.name("q")
                    self.emit(depth, f"{new} = {r.choice(['add', 'xor', 'sub'])} (mul {total} 31) {x}")
                    total = new
                self.emit(depth, f"log Sum({total})")
            if self.results:
                self.emit(depth, "return " + " ".join(self.atom(scope) for _ in range(self.results)))
        self.block(1, scope, r.randrange(3, 14), 0, end)
        self.emit(0, "}")

    def block(self, depth, scope, size, nest, end):
        """Statements, then `end`. Returns the final scope."""
        r = self.r
        scope = list(scope)
        for _ in range(size):
            kind = r.random()
            if kind < .45:
                op, x = r.choice(BINARY), self.name()
                self.emit(depth, f"{x} = {op} {self.atom(scope)} {self.atom(scope)}")
                scope.append(x)
            elif kind < .50:
                x, op = self.name(), r.choice(["shl", "shr"])
                self.emit(depth, f"{x} = {op} {r.choice([0, 1, 8, 96, 160, 255, 256])} {self.atom(scope)}")
                scope.append(x)
            elif kind < .53:
                x = self.name()
                self.emit(depth, f"{x} = {r.choice(['caller', 'callvalue', 'self', 'timestamp', 'selfbalance'])}")
                scope.append(x)
            elif kind < .56:
                x, m = self.name(), self.name()
                self.emit(depth, f"{m} = or 1 {self.atom(scope)}")
                self.emit(depth, f"{x} = mulmod {self.atom(scope)} {self.atom(scope)} {m}")
                scope += [x, m]
            elif kind < .58:
                # a*b/c fits when b <= c.
                a, b, c, x = self.name(), self.name(), self.name(), self.name()
                self.emit(depth, f"{c} = or 1 {self.atom(scope)}")
                self.emit(depth, f"{b} = mod {self.atom(scope)} {c}")
                self.emit(depth, f"{x} = muldiv {self.atom(scope)} {b} {c}")
                scope += [b, c, x]
            elif kind < .60:
                h, d, x = self.name(), self.name(), self.name()
                self.emit(depth, f"{d} = or 1 {self.atom(scope)}")
                self.emit(depth, f"{h} = mod {self.atom(scope)} {d}")
                self.emit(depth, f"{x} = divwide {h} {self.atom(scope)} {d}")
                scope += [h, d, x]
            elif kind < .72:
                self.storage(depth, scope)
            elif kind < .76:
                e = r.randrange(2)
                self.emit(depth, f"log E{e}({', '.join(self.atom(scope) for _ in self.events[e])})")
            elif kind < .80:
                fail = r.choice(["", " else Plain()", f" else Bad({self.atom(scope)}, {self.atom(scope)})",
                                 ' else "a reason that is longer than one word of text"'])
                self.emit(depth, f"require (ne {self.atom(scope)} {self.atom(scope)}){fail}")
            elif kind < .84 and self.arrays:
                a, n = r.choice(self.arrays)
                i, x = self.name(), self.name()
                self.emit(depth, f"{i} = mod {self.atom(scope)} {n}")
                if r.random() < .5:
                    self.emit(depth, f"astore {a} {i} {self.atom(scope)}")
                else:
                    self.emit(depth, f"{x} = aload {a} {r.choice([i, r.randrange(n)])}")
                    scope.append(x)
                scope.append(i)
            elif kind < .90:
                f = r.choice(list(self.functions)[-3:])
                count, results = self.functions[f]
                xs = [self.name() for _ in range(results)]
                self.emit(depth, (f"({', '.join(xs)}) = " if xs else "") +
                          f"invoke {f}({', '.join(self.atom(scope) for _ in range(count))})")
                scope += xs
            elif kind < .95 and nest < 3:
                self.conditional(depth, scope, nest)
            elif nest < 2 and self.loops < 2:
                self.loop(depth, scope, nest)
        end(depth, scope)
        return scope

    def storage(self, depth, scope):
        r = self.r
        f = r.choice(list(self.families))
        keys, fields, kind = self.families[f]
        ks = []
        for k in keys:
            v = self.name("k")
            mask = {"address": 2**160-1, "uint8": 1, "uint256": MAX}[k]
            self.emit(depth, f"{v} = and {self.atom(scope)} {mask}")
            ks.append(v)
        name, bits = r.choice(fields)
        at = f + (f"[{', '.join(ks)}]" if ks else "") + (f":{name}" if name and ks else "")
        if name and not ks:
            at = f"{f}.{name}"
        t = "t" if kind == "transient" else "s"
        if r.random() < .5:
            x = self.name()
            self.emit(depth, f"{x} = {t}load {at}")
            scope.append(x)
        else:
            v = self.name()
            self.emit(depth, f"{v} = and {self.atom(scope)} {2**bits-1}")
            self.emit(depth, f"{t}store {at} {v}")

    def conditional(self, depth, scope, nest):
        r = self.r
        outs = [self.name("j") for _ in range(r.randrange(0, 3))]
        head = f"({', '.join(outs)}) = " if outs else ""
        self.emit(depth, f"{head}if {self.atom(scope)} {{")

        def end(d, s):
            self.emit(d, "yield " + " ".join(self.atom(s) for _ in outs))
        self.block(depth+1, scope, r.randrange(0, 5), nest+1, end)
        self.emit(depth, "} else {")
        self.block(depth+1, scope, r.randrange(0, 5), nest+1, end)
        self.emit(depth, "}")
        scope += outs

    def loop(self, depth, scope, nest):
        r = self.r
        self.loops += 1
        i, vs = self.name("i"), [self.name("v") for _ in range(r.randrange(0, 4))]
        outs = [self.name("o") for _ in range(r.randrange(0, 3))]
        head = f"({', '.join(outs)}) = " if outs else ""
        init = ", ".join([f"{i} = 0"] + [f"{v} = {self.atom(scope)}" for v in vs])
        self.emit(depth, f"{head}loop ({init}) bound 5 {{")
        inner = scope + [i] + vs
        self.emit(depth+1, f"if (ge {i} {r.randrange(1, 6)}) {{")
        self.emit(depth+2, "break " + " ".join(self.atom(inner) for _ in outs))
        self.emit(depth+1, "}")

        def end(d, s):
            step = self.name()
            self.emit(d, f"{step} = add {i} 1")
            self.emit(d, f"continue {step} " + " ".join(self.atom(s) for _ in vs))
        self.block(depth+1, inner, r.randrange(1, 7), nest+1, end)
        self.emit(depth, "}")
        scope += outs


def trial(node, seed, calls, options=None):
    rng = random.Random(seed ^ 0x5eed)
    text = Maker(seed, seed % 3 == 2).program()
    try:
        out = codegen.compile(ir.parse(text), options or codegen.Options(
            runs=rng.choice([1, 200, 10000]), width=rng.choice([4, 24]), packing=rng.random() < .7))
        people = [0xa11ce000+i for i in range(2)]
        pair = chain.Pair(node, people)
        a, _ = pair.deploy(people[0], out)
        good = 0
        for _ in range(calls):
            m = rng.choice(out.program.methods)
            args = []
            for t, _ in m.words():
                x = rng.choice([0, 1, 2, 5, 255, MAX, 2**128, rng.randrange(2**160), rng.randrange(2**256)])
                bits = ir.scalar_bits(t)
                if rng.random() < .97 and not ir.valid_word(t, x):
                    x = (x % 2**bits) << (256-bits if t.startswith("bytes") else 0)
                    x = x >> 1 if t.startswith("int") else x
                args.append(x)
            ok, _, _ = pair.call(rng.choice(people), a, chain.calldata(m.signature, *args),
                                 rng.choice([0, 0, 0, 7]))
            good += ok
        return Counter(programs=1, calls=calls, good=good, size=len(out.runtime), spills=out.spills, shared=len(out.hints["functions"]),
                       claimed=pair.claimed, used=pair.used, promised=pair.promised)
    except Exception:
        path = Path(tempfile.gettempdir()) / f"core_random_{seed}.ir"
        path.write_text(text)
        print(f"seed {seed} failed, program saved to {path}", flush=True)
        raise


def little(n):
    """Why the runs say too little about the compiler."""
    return [text for text, bad in (
        (f"only {n['good']} of {n['calls']} calls succeed", n["good"] < SUCCEED * n["calls"]),
        (f"the compiler promises no gas for {n['calls'] - n['claimed']} calls", n["claimed"] < n["calls"]),
        (f"the successful calls use only {n['used']:,} of {n['promised']:,} gas that the compiler promises", n["used"] < USED * n["promised"])) if bad]


def reported(node):
    """A full round of a loop where only the error of a check reads `last`. The value lives in memory then, and the check
    has to come before the round overwrites it. Random programs hardly ever get there."""
    n, line = 16, "\n    ".join
    text = f"""contract Rounds
error Bad(uint256, uint256)
method f(uint256 n, uint256 m) view returns (uint256) {{
  o = loop (i = 0, x = n, last = 99, w = 0) bound 5 {{
    if (ge i 5) {{
      break (add x w)
    }}
    {line(f"b{j} = add (mul i {j+3}) (div m {j+2})" for j in range(n))}
    y = add x m
    require (ne y 7) else Bad(last, i)
    {line(f"c{j} = xor (mul {f'c{j-1}' if j else 'x'} b{j}) b{(5*j+1) % n}" for j in range(n))}
    s = add i 1
    continue s y y c{n-1}
  }}
  return o
}}
"""
    for width in (4, 24):
        out = codegen.compile(ir.parse(text), codegen.Options(width=width))
        pair = chain.Pair(node, [0xa11ce000])
        a, _ = pair.deploy(0xa11ce000, out)
        for args in ((3, 4), (5, 1), (1, 2), (1, 9)):
            pair.call(0xa11ce000, a, chain.calldata("f(uint256,uint256)", *args))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seed", type=int)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--seconds", type=float, default=45)
    ap.add_argument("--programs", type=int, help="run this many programs, however long they take")
    ap.add_argument("--calls", type=int, default=16)
    a = ap.parse_args(argv)
    began, n = time.time(), Counter()
    with chain.anvil() as node:
        reported(node)
        for seed in [a.seed] if a.seed is not None else range(a.start, a.start+(a.programs or 100000)):
            n += trial(node, seed, a.calls)
            if not a.programs and time.time()-began > a.seconds:
                break
    print(f"{n['programs']} random programs, {n['calls']} calls ({n['good']} successful), {n['size']:,} bytes of runtime, "
          f"{n['spills']} spilled values, {n['shared']} shared functions, {n['claimed']} calls at exactly the claimed gas, "
          f"of which the successful ones use {100*n['used']//max(1, n['promised'])} %, all agree")
    # A single program can be one that always reverts.
    faults = little(n) if a.seed is None else []
    for line in faults:
        print(line)
    return bool(faults)


if __name__ == "__main__":
    sys.exit(main())
