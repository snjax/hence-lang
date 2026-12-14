"""Render a reified source AST for kernel comparison. No bytecode dependency."""
import json
import re

from auto_ast import expr, node, rules


def quote(s):
    if not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", s):
        raise ValueError("unsupported identifier")
    return json.dumps(s)


def seq(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def term(x):
    k, *args = x
    if k == "scalar":
        return f"(.scalar {quote(args[0])})"
    if k in ("lit", "arg"):
        return f"(.{k} {args[0]})"
    return f"(.{k} {term(args[0])} {term(args[1])})"


def clauses(rs):
    def rule(op, name, x):
        if op == "unknown":
            t = f".write (.scalar {quote(name)}) .unknown"
        elif op == "check":
            t = f".check {term(x)}"
        elif op == "require":
            t = f".require {term(x)} none"
        else:
            t = f".write (.scalar {quote(name)}) (.{op} {term(x)})"
        return "⟨[], " + t + "⟩"
    return seq(rule(*r) for r in rules(rs))


def model(d):
    ms = d["methods"]
    for j, m in enumerate(ms):
        if m["output"] not in ("unit", "uint") or m["mutability"] not in ("view", "nonpayable", "pure"):
            raise ValueError("invalid mutability")
        yield f"""def m{j} : Method :=
  {{name := {quote(m['name'])}, inputs := {seq(['.uint']*len(m['inputs']))}, output := .{m['output']},
   mutability := .{m['mutability']}, body := {clauses(m['body'])},
   result := {term(expr(m['result']))}}}"""
    inv = []
    for item in d["invariants"]:
        kind, fields = node(item)
        if kind != "holds":
            raise ValueError("expected scalar invariant")
        inv.append(".holds " + term(expr(fields["predicate"])))
    ids = range(len(ms))
    meth = seq(f"m{j}" for j in ids)
    yield f"""def spec : Contract :=
  {{name := {quote(d['name'])}, scalars := {seq(map(quote, d['scalars']))}, invariants := {seq(inv)},
   creation := {clauses(d['creation'])}, methods := {meth}}}

theorem parsed : Source.Translation source ⟨spec,[]⟩ := ⟨by decide +kernel⟩"""
