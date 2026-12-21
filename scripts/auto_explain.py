"""Read-only diagnostics for the default Auto proposal. No proof inputs."""
from pathlib import Path
import sys

import auto_parameter

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
try:
    from backend import auto, auto_word
    from scripts import auto_fullmath
    from scripts.auto_ast import expr, node, preconditions, rules, unconditional
finally:
    sys.path.pop(0)


def abi_type(param):
    if param["type"] == "tuple":
        return "(" + ",".join(map(abi_type, param["components"])) + ")"
    return param["type"]


def signature(item):
    name = item.get("name", item["type"])
    fields = [("indexed " if p.get("indexed") else "") + abi_type(p) for p in item["inputs"]]
    outputs = ", ".join(map(abi_type, item.get("outputs", [])))
    return name + "(" + ",".join(fields) + ")" + (" -> " + outputs if outputs else "")


def location(key, bind=None):
    if isinstance(key, tuple):
        _, field, owner = key
        return f"{field}[{term(owner, bind=bind)}]"
    return key


BINARY = {"le": "<=", "lt": "<", "eq": "==", "ne": "!=", "add": "+", "sub": "-",
          "mul": "*", "div": "/", "mod": "%"}


def term(t, level=0, bind=None):
    """Parenthesize even associative-looking subtractions and integer divisions."""
    op, x, *args = t
    if op == "scalar":
        return location(x, bind)
    if op == "arg":
        return bind if bind and x == 0 else f"${x+1}"
    if op == "sender":
        return "msg.sender"
    if op == "boolean":
        return str(x).lower()
    if op == "addr":
        return f"0x{x:040x}"
    if op == "lit":
        return "MAX_UINT256" if x == auto_word.MAX else str(x)
    if digits := auto_word.pair(t):
        return "uint512(" + ", ".join(term(i, bind=bind) for i in digits) + ")"
    prec = 3 if op in ("mul", "div", "mod") else 2 if op in ("add", "sub") else 1
    left, right = term(x, prec, bind), term(args[0], prec + 1, bind)
    result = f"{left} {BINARY[op]} {right}"
    return "(" + result + ")" if level > prec else result


def invariant(item):
    kind, d = node(item)
    if kind == "sum":
        return f"sum({d['field']}) = {term(expr(d['total']))}"
    if kind == "every":
        return "each owner, " + term(expr(d["predicate"]), bind="owner")
    return term(expr(d["predicate"]))


def unique(items):
    return list(dict.fromkeys(items))


def method_id(m):
    return m["name"], tuple(m["inputs"])


def targets(body):
    # Declared footprint includes inferred fields even if a self-payment
    # cancels out or a global invariant replaces a slot by a formula.
    return unique(location(key) for op, key, _ in rules(unconditional(body))
                  if op in ("assign", "debit", "credit", "unknown", "constrain"))


def notice(n):
    return n.name + "(" + ", ".join(map(term, n.args)) + ")"


def constructor(data):
    spec = data["ast"]["contract"]
    body = data.get("constructor", {}).get("body", spec["creation"])
    params = next((i for i in data["abi"] if i["type"] == "constructor"), None)
    yield signature(params) if params else "constructor()"
    yield "  Default  zero"
    for op, key, value in rules(body):
        if op in ("assign", "credit"):
            sign = "=" if op == "assign" else "+="
            yield f"  Init     {location(key)} {sign} {term(value)}"
        elif op == "require":
            yield "  Require  " + term(value) + (" else " + notice(key) if key else "")
        elif op != "check":
            raise ValueError(f"unsupported constructor clause {op}")


class Report:
    def __init__(self):
        self.arms = {}
        self.wide = {}

    def transition(self, m, checks, sensitive, writes):
        # Keep source locations distinct from a proposed physical layout.
        # Snapshot before the scheduler shares debit tests across alias arms.
        items = list(rules(m["body"]))
        explicit = {auto_word.constants(t) for t, (required, _) in preconditions(items).items() if required}
        lines = []
        for test, why in checks.items():
            label = "Require" if test in explicit or why else "Implicit"
            lines.append(f"{label:<10}" + term(test) + (" else " + notice(why) if why else ""))
        lines.extend("Implicit  " + term(test) for test in sensitive)
        for k, t in writes.items():
            if t == ("scalar", k):
                lines.append(f"Unchanged {location(k)}")
            else:
                lines.append(f"Update    {location(k)} = {term(t)}")
        lines.extend("Emit      " + notice(n) for op, n, _ in items if op == "emit")
        if m["output"] != "unit":
            lines.append("Return    " + term(expr(m["result"])))
        self.arms.setdefault(method_id(m), []).append((m.get("path_conditions", ()), lines))

    def arithmetic(self, m, products, quotients, wide_checks, wide_slots, writes):
        # The scheduler may run more than once when relocating jump targets.
        flags = self.wide.setdefault(method_id(m), set())
        if products or any(t[0] == "mul" and k in wide_slots for k, t in writes.items()):
            flags.add("512-bit product")
        if wide_checks:
            flags.add("two-word sum")
        for _, block in quotients.values():
            flags.add("two-word sum" if block in (auto_fullmath.SUM_UP, auto_fullmath.SUM_DOWN)
                      else "512-bit product")
        if "uintHi" in m["inputs"]:
            flags.add("512-bit ABI pair, high word first")
        if m["output"] == "uint" and expr(m["result"]) in {("scalar", k) for k in wide_slots}:
            flags.add("reject nonzero high word on uint256 return")

    def render(self, data, image):
        spec = data["ast"]["contract"]
        yield "Default plan, pending verification. $1 is the first ABI word."
        yield "Updates are simultaneous. Right sides use entry values."
        yield "Entry     Nonpayable, complete static arguments, trailing bytes ignored"
        yield "Dispatch  No fallback or receive. Unknown selectors revert."
        yield "Calls     No external calls. No reentrancy lock required."
        if spec["invariants"]:
            for item in spec["invariants"]:
                yield "Invariant " + invariant(item)
        for name in image.slots:
            width = "512 bits" if name in image.wide else "256 bits"
            yield f"Stored    {name} ({width})"
        for name in image.banks:
            yield f"Stored    {name}[owner] (256 bits)"
        for name, value in image.derived.items():
            yield f"Derived   {name} = {term(value)}"
        for item in data["abi"]:
            if item["type"] in ("event", "error"):
                yield f"{item['type'].capitalize():<10}" + signature(item)
        yield ""
        yield from constructor(data)
        abi = [item for item in data["abi"] if item["type"] == "function"]
        for m, item, tag in zip(spec["methods"], abi, data["selectors"], strict=True):
            key = method_id(m)
            yield ""
            yield f"0x{tag:08x} {signature(item)}  {item['stateMutability']}"
            yield "  May write " + (", ".join(targets(m["body"])) or "nothing")
            if flags := self.wide.get(key):
                yield "  Width     " + ", ".join(sorted(flags))
            arms = self.arms[key]
            # Factor only a common prefix. Preserve error order within each arm.
            common = []
            for group in zip(*(lines for _, lines in arms)):
                if len(set(group)) != 1:
                    break
                common.append(group[0])
            yield from ("  " + line for line in common)
            if any(lines != common for _, lines in arms):
                for predicates, lines in arms:
                    yield "  When      " + " && ".join(map(term, predicates))
                    yield from ("    " + line for line in lines[len(common):] or ["No further effects"])


def describe(data):
    report = Report()
    pinned = auto_parameter.reserve(data, None) if "constructor" in data else None
    image = auto.compile_ast(data, pinned=pinned, explain=report)
    return "\n".join(report.render(data, image))
