"""Render a reified source AST for kernel comparison. No bytecode dependency."""
import json
import re

from auto_ast import expr, node, rules, unconditional


def quote(s):
    ident = "[A-Za-z_][A-Za-z_0-9]*"
    # Indexed fields have source-inexpressible separators and a numeric address.
    if not re.fullmatch(rf"{ident}(?:\${ident}\$[0-9]+)?", s):
        raise ValueError("unsupported identifier")
    return json.dumps(s)


def seq(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def term(x):
    k, *args = x
    if k == "scalar" and isinstance(args[0], tuple):
        if args[0][0] == "relation":
            _, name, x, y = args[0]
            return f"(.relation {quote(name)} {term(x)} {term(y)})"
        _, name, owner = args[0]
        return f"(.field {quote(name)} {term(owner)})"
    if k == "scalar":
        return f"(.scalar {quote(args[0])})"
    if k == "sender":
        return ".sender"
    if k == "boolean":
        return "(.boolean true)" if args[0] else "(.boolean false)"
    if k in ("lit", "arg", "addr"):
        return f"(.{k} {args[0]})"
    return f"(.{k} {term(args[0])} {term(args[1])})"


def types(ts):
    return seq({"uintHi": ".uintHi", "uintLo": ".uintLo", "uint": ".uint", "address": ".address", "bool": ".bool"}[t] for t in ts)


def error(name, ts):
    return f"⟨{quote(name)}, {types(ts)}⟩"


def event(decl):
    flags = seq(str(i).lower() for i in decl["indexed"])
    return f"⟨{quote(decl['name'])}, {types(decl['inputs'])}, {flags}⟩"


def notice(n):
    return f"⟨{quote(n.name)}, {types(n.inputs)}, {seq(map(term, n.args))}⟩"


def clauses(rs):
    def rule(guards, op, name, x):
        if op == "unknown":
            t = f".write {term(('scalar', name))} .unknown"
        elif op == "constrain":
            caps, predicate = x
            t = f".write {term(('scalar', name))} (.constrain {seq(map(term, caps))} {term(predicate)})"
        elif op == "emit":
            t = f".emit {notice(name)}"
        elif op == "check":
            t = f".check {term(x)}"
        elif op == "require":
            reason = "none" if name is None else f"(some {notice(name)})"
            t = f".require {term(x)} {reason}"
        else:
            t = f".write {term(('scalar', name))} (.{op} {term(x)})"
        return "⟨" + seq(term(expr(g)) for g in guards) + ", " + t + "⟩"
    return seq(rule(row["guards"], *r) for row, r in zip(rs, rules(unconditional(rs)), strict=True))


def model(d, constructor=None, *, closed="decide +kernel", indexed=False):
    if d.get("relations") and not indexed:
        raise ValueError("binary relations require an indexed relation proof")
    ms = d["methods"]
    for j, m in enumerate(ms):
        if m["output"] not in ("unit", "uint", "bool", "address") or m["mutability"] not in ("view", "nonpayable", "pure"):
            raise ValueError("invalid mutability")
        yield f"""def m{j} : Method :=
  {{name := {quote(m['name'])}, inputs := {types(m['inputs'])}, output := .{m['output']},
   mutability := .{m['mutability']}, body := {clauses(m['body'])},
   result := {term(expr(m['result']))}}}"""
    inv = []
    for item in d["invariants"]:
        kind, fields = node(item)
        if kind == "sum":
            inv.append(f".sum {quote(fields['field'])} {term(expr(fields['total']))}")
            continue
        if kind not in ("holds", "every"):
            raise ValueError("expected a scalar, sum or per-entity invariant")
        inv.append(f".{kind} " + term(expr(fields["predicate"])))
    ids = range(len(ms))
    meth = seq(f"m{j}" for j in ids)
    errors = seq(error(e["name"], e["inputs"]) for e in d["errors"])
    extra = f", errors := {errors}" if d["errors"] else ""
    if d["addresses"]:
        extra += f", addresses := {seq(map(quote, d['addresses']))}"
    if d["fields"]:
        extra += f", fields := {seq(map(quote, d['fields']))}"
    if d.get("relations"):
        extra += f", relations := {seq(map(quote, d['relations']))}"
    if d["events"]:
        extra += f", events := {seq(map(event, d['events']))}"
    yield f"""def spec : Contract :=
  {{name := {quote(d['name'])}, scalars := {seq(map(quote, d['scalars']))}, invariants := {seq(inv)},
   creation := {clauses(d['creation'])}, methods := {meth}{extra}}}"""
    if constructor is None:
        yield f"\ntheorem parsed : Source.Translation source ⟨spec,[]⟩ := ⟨by {closed}⟩"
    else:
        yield f"""def ctor : Method :=
  {{name := "constructor", inputs := {types(constructor['inputs'])}, output := .unit,
   mutability := .nonpayable, body := {clauses(constructor['body'])}}}

theorem parsed : Source.Factory.Translation source ⟨⟨spec,[]⟩,ctor⟩ := ⟨by {closed}⟩"""
