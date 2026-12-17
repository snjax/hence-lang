"""Coalesce a checked quotient and six private correction steps.

The transformation only proposes code. Sequence replay compares the original
Flow to the independently decoded DIV, MUL, LT and ADD instructions.
"""
from collections import Counter
from dataclasses import replace


def _arguments(steps, call):
    for step in steps:
        yield from step.args
    for _, src in call.writes:
        yield src


def _operands(steps, effect):
    for step in steps:
        for test in step.before:
            yield from test[1:]
    if effect:
        for test in effect["tests"]:
            yield from test[1:]
        for _, value in effect["writes"]:
            yield value


def _correction(block, index, uses):
    if len(block) != 7 or block[0][0] != "div":
        return False
    _, n, d = block[0]
    q, p, r, a, b, c = (["temp", index + i] for i in range(6))
    one = ["lit", 1]
    return (list(block[1:]) == [
        ["mul", q, d], ["sub", n, p], ["add", r, one], ["div", one, a],
        ["sub", one, b], ["add", q, c],
    ] and [uses[index + i] for i in range(6)] == [2, 1, 1, 1, 1, 1])


def compact(call):
    """Keep the original order, never fuse across a call, log or condition."""
    if not call.reads or (call.effect and call.effect["logs"]):
        return call
    steps = (call, *call.following)
    if not any(len(step.before) >= 7 for step in steps):
        return call
    uses = Counter(i for kind, i in _operands(steps, call.effect) if kind == "temp")
    uses.update(int(arg[4:]) for arg in _arguments(steps, call) if arg.startswith("temp"))
    renamed = {}
    index = 0

    def bind():
        nonlocal index
        renamed[index] = len(renamed)
        index += 1

    def operand(v):
        return ["temp", renamed[v[1]]] if v[0] == "temp" else v

    def arg(src):
        return f"temp{renamed[int(src[4:])]}" if src.startswith("temp") else src

    def rewrite(tests, *, fuse=True):
        nonlocal index
        out = []
        i = 0
        while i < len(tests):
            op, a, b = tests[i]
            if fuse and op == "div" and _correction(tests[i:i+7], index, uses):
                op = "divUp"
                i += 6
                index += 6
            out.append([op, operand(a), operand(b)])
            if op in ("mul", "div", "sub", "add", "divUp"):
                bind()
            i += 1
        return out

    rows = []
    for j, step in enumerate(steps):
        # Typed errors refer to the original entry test and binding numbers.
        before = tuple(rewrite(step.before, fuse=j != 0 or not call.errors))
        rows.append(replace(step, before=before, args=tuple(map(arg, step.args))))
        if j in call.reads:
            bind()
    if index == len(renamed):
        return call
    effect = call.effect
    if effect:
        tests = rewrite(effect["tests"], fuse=False)
        effect = dict(effect, tests=tests, writes=[[k, operand(v)] for k, v in effect["writes"]])
    return replace(rows[0], following=tuple(rows[1:]), effect=effect,
                   writes=tuple((k, arg(src)) for k, src in call.writes))
