"""Outline the same checked expression fed by two distinct call frames.

The view supplies a calldata word, the action a measured value. The
other inputs have to be the same ordered reads. A match only proposes
a layout. Both entries are re-lifted from the resulting linked bytes.
"""
from dataclasses import dataclass, replace

from . import fixed_remote, fixed_sends, fixed_updates


@dataclass(frozen=True)
class Formula:
    label: str
    argument: int
    source: int
    count: int
    body: str
    retired: tuple[int, ...] = ()
    # The first reply replaces the final target slot. The last measurement
    # consumes a copied target, so view padding is still unchanged.
    packed: bool = False

    def view(self, n):
        # First site falls into the shared routine. Keep the return PC below
        # its results. Both callers discard all arithmetic locals on exit.
        padding = "0 " * (self.source - n - 1)
        return (f"{padding}{4+32*self.argument} LOAD @{self.label}Reply {self.label}: DEST "
                f"{self.body} DUP{self.count+1-len(self.retired)} JUMP {self.label}Reply: DEST 0 STORE")

    def action(self):
        # Same ordered replies, measured input, return address.
        return f"@{self.label}Pay @{self.label} JUMP {self.label}Pay: DEST"


def _match(pair, read, call, *, retire=False, packed=False):
    # A single live output feeds the last request. Disallow outstanding
    # effects or writes, earlier arithmetic and intermediate storage reads.
    n, rows = pair.count, read.after
    if (call.writes or call.effect or len(call.reads) <= n or not call.following
            or len(call.following) in call.reads or len(rows) < 2
            or read.result != ("temp", n+len(rows)-1)
            or any(op not in fixed_updates.ARITHMETIC for op, _, _ in rows)):
        return
    step = call.following[-1]
    if any(fixed_updates.results(s.before) for s in (call, *call.following[:-1])):
        return
    # A measured difference stays private. Its second operand cannot
    # retire the top word before the shared block in the direct schedule.
    if (len(step.before) <= len(rows) or step.before[0][0] != "sub"
            or step.before[0][2] == ["temp", len(call.reads)-1]
            or any(op in (*fixed_updates.ARITHMETIC, "divUp") for op, _, _ in step.before[1+len(rows):])):
        return
    base = len(call.reads) + 1
    result = base + len(rows) - 1
    if (not step.args or step.args[-1] != f"temp{result}"
            or any(arg.startswith("temp") for arg in step.args[:-1])
            or result + n + 2 > 16
            or any(v[0] not in ("lit", "arg", "temp") or v[0] == "temp" and v[1] != result
                   for _, a, b in step.before[1+len(rows):] for v in (a, b))):
        return
    inputs = {i for _, a, b in rows for k, i in (a, b) if k == "arg"}
    if len(inputs) != 1 or any(k not in ("arg", "lit", "temp") for _, a, b in rows for k, _ in (a, b)):
        return
    argument, = inputs

    def rebind(v, external, offset):
        kind, i = v
        if kind == "arg":
            return ["temp", external]
        if kind == "temp" and i >= n:
            return ["temp", i + offset]
        return v

    def program(external, offset):
        return tuple([op, rebind(a, external, offset), rebind(b, external, offset)] for op, a, b in rows)

    if program(base-1, base-n) != step.before[1:1+len(rows)]:
        return
    positive = {tuple(b) for s in (read, *read.following) for op, a, b in s.before
                if op == "lt" and a == ["lit", 0] and b[0] == "temp"}
    ops = program(base-1, base+1-n)
    # Physical temporaries include a hidden return PC at base. Only
    # intermediate values above that PC can be dropped. Both continuations
    # use the final result alone and no other arithmetic local.
    parts, retired = _schedule(ops, base+1, positive, keep=base+1, retire=retire, displaced=2 if packed else 0)
    body = " ".join(parts)
    return Formula(f"formula{pair.query}", argument, base, len(rows), body,
                   tuple(sorted(index - 1 for index in retired)), packed)


def borrow(prefixes, reads, calls, windows):
    """Relocate the first reply when two shared reads feed a measured action.

    Both keys must be retained addresses. A third, private read reuses one
    of them, and its result is consumed by the initial checked subtraction.
    All continuations share the same stack layout until the arithmetic.
    """
    actions = fixed_sends._groups(calls)
    queries = list(fixed_remote.groups(reads))
    for pair in prefixes:
        call = actions[pair.sequence][0][0]
        if pair.formula and pair.count == 2 and len(call.reads) == 3:
            steps = (call, *call.following)
            targets = {call.target, steps[1].target}
            if (call.reads[-1] == len(steps)-2 and steps[-2].target in targets
                    and steps[-1].before[0][1] == ["temp", 2]
                    and all((steps[j].tag, steps[j].args) in windows for j in call.reads)
                    and fixed_sends._target_cache(call, targets, 0) == targets):
                read = queries[pair.query][0][0]
                plan = _match(pair, read, call, retire=bool(pair.formula.retired), packed=True)
                pair = replace(pair, formula=plan)
        yield pair


def discover(prefixes, reads, calls, *, retire=False):
    """Only charge the aliases which execute the new subroutine."""
    actions = fixed_sends._groups(calls)
    queries = list(fixed_remote.groups(reads))
    plans, delta = [], {}
    for pair in prefixes:
        views, keys = queries[pair.query]
        group = actions[pair.sequence]
        read, call = views[0], group[0][0]
        plan = _match(pair, read, call, retire=retire)
        if plan:
            # Compare both continuations to the private schedules. All
            # external calls, guards outside the expression and cold loads
            # are unchanged. The view falls through and the action jumps.
            original = fixed_remote._layout(read, keys, continuation=True)[-1]
            view_cost = fixed_updates.local_cost(" ".join(original))[0]
            compute = fixed_updates.local_cost(plan.body)[0]
            for row in views:
                delta[row.name] = view_cost - (compute + 27 + 2*(plan.source-pair.count-1))
            for row, _ in group:
                delta[row.name] = _action_delta(row, plan, compute)
            pair = replace(pair, formula=plan)
        plans.append(pair)
    return tuple(plans), delta


def _schedule(ops, depth, positive, *, keep=0, retire=True, live=(), displaced=0):
    """Track logical temporaries independently of their physical DUP positions."""
    last = {i: at for at, (_, a, b) in enumerate(ops, 1) for k, i in (a, b) if k == "temp"}
    retired = set()

    def resolve(v, depth):
        if v[0] == "temp":
            pos = -displaced if v[1] == 0 else v[1] - sum(t < v[1] for t in retired)
            v = ("temp", pos)
        return fixed_updates.source_word(v, depth - len(retired))

    def consume(index, at):
        if index < keep or last[index] != at or index in live:
            return False
        # The view's checked multiply expects its original push order.
        # Sequence-only replay also accepts commutation of the product.
        op, left, _ = ops[at-1]
        if keep and op == "mul" and tuple(left) != ("temp", index):
            return False
        retired.add(index)
        return True

    parts = list(fixed_updates.requirements(ops, "@reject JUMPI", depth, positive=positive,
                                             resolve=resolve, consume=consume if retire else None))
    return parts, retired


def _action_delta(call, plan, compute):
    # The baseline can consume a temporary on its last use. Replicate
    # the original schedule, charging only the body between the guards.
    step = call.following[-1]
    live = {int(arg[4:]) for arg in step.args if arg.startswith("temp")}
    live.update(i for _, a, b in step.before[1+plan.count:] for k, i in (a, b) if k == "temp")
    positive = {tuple(b) for s in (call, *call.following[:-1]) for op, a, b in s.before
                if op == "lt" and a == ["lit", 0] and b[0] == "temp"}
    parts, _ = _schedule(step.before[:1+plan.count], len(call.reads), positive, live=live)
    # Two PUSHes, two JUMPs, two DESTs and DUP of the return PC.
    return fixed_updates.local_cost(" ".join(parts[1:]))[0] - compute - 27
