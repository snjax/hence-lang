"""Find a common prefix of remote views and locked actions before assembly.

Each arm has its own continuation after the shared reads and optionally
a shared arithmetic block. The arm supplies its own labels
and its own destination keys. The bytecode lifter follows the two kinds of
entry separately, including the acquire and release on the action path.
"""
from dataclasses import dataclass
from typing import TYPE_CHECKING

from . import fixed_remote, fixed_sends, fixed_updates


if TYPE_CHECKING:
    from .fixed_formula import Formula


@dataclass(frozen=True)
class Prefix:
    query: int
    sequence: int
    count: int
    order: tuple[int, ...]
    formula: "Formula | None" = None

    @property
    def target(self):
        return f"sequence{self.sequence}"

    @property
    def view(self):
        return f"answer{self.query}"

    @property
    def action(self):
        return f"continue{self.sequence}"


def _compatible(read, targets, call, slots):
    """Check that both continuations see exactly the same input stack shape."""
    n = len(targets)
    if (not n or targets != tuple(range(1 + len(read.following))) or
            n != len(slots) or n * 2 + 1 > 16 or
            call.reads[:n] != tuple(range(n)) or call.caller is not None or call.errors):
        return
    steps = (call, *call.following)[:n]
    if set(s.target for s in steps) != set(slots):
        return
    for r, c in zip((read, *read.following), steps, strict=True):
        if (r.tag, r.args, r.before) != (c.tag, c.args, c.before):
            return
        # No cached calldata words, slot substitutions or intermediate
        # calculations. Both schedules leave one word per read on top.
        if fixed_updates.results(c.before) or not set(c.args) <= {"self", "sender"}:
            return
        if any(k not in ("lit", "temp") for _, a, b in c.before for k, _ in (a, b)):
            return
    # Every returned word must be live at the view continuation. It then
    # has the same index in the two schedules, regardless of later uses.
    used = {i for _, a, b in read.after for k, i in (a, b) if k == "temp"}
    if not set(range(n)) <= used:
        return
    return tuple(next(i for i, s in enumerate(steps) if s.target == k) for k in slots)


def _request_cost(read):
    # The view uses MSIZE twice when the first request has no arguments.
    # Later it remembers words across short requests but uses literal
    # offsets. The action remembers only the previous request, and uses
    # MSIZE at each new high-water mark. CALLER/ADDRESS + PUSH + MSTORE
    # costs 8 for a word that the view would have skipped.
    cost = 0 if read.args else 2
    width = len(read.args)
    peak = width
    for words in list(fixed_remote._argument_writes(read, True))[1:]:
        cost += 8 * words[width:].count(None)
        cost -= max(0, len(words) - peak)
        width = len(words)
        peak = max(peak, width)
    return cost


def discover(reads, calls):
    """One candidate per pair of grouped programs, no ABI-specific names."""
    if not any(r.following for r in reads) or not any(c.reads for c in calls):
        return (), {}
    queries = list(fixed_remote.groups(reads))
    actions = fixed_sends._groups(calls)
    taken = set()
    prefixes, savings = [], {}
    for j, group in enumerate(actions):
        call, keys = group[0]
        if len(group) < 2 or not call.reads:
            continue
        slots = tuple(keys[k] for k in fixed_sends.varying_keys(group))
        for i, (rows, targets) in enumerate(queries):
            if i in taken or len(rows) < 2:
                continue
            order = _compatible(rows[0], targets, call, slots)
            if not order:
                continue
            taken.add(i)
            prefixes.append(Prefix(i, j, len(targets), order))
            # Both paths push a continuation, DUP it, JUMP and land (+15).
            # Only cached keys after the first use SWAP/SLOAD/SWAP in
            # place. The first key is on top already. A view previously
            # used DUP for every key, while an action could keep copies.
            budget = fixed_sends._headroom(call, len(slots), live=True)
            if call.effect and len(call.effect["writes"]) > 1:
                budget = 0
            cached = fixed_sends._target_cache(call, slots, budget)
            later = len(cached - {call.target})
            query_extra = 15 + 3 * (later - int(call.target in cached)) + _request_cost(rows[0])
            action_extra = 15 + 3 * min(budget, later)
            for row in rows:
                savings[row.name] = -query_extra - (11 if row is rows[-1] else 0)
            for c, _ in group:
                savings[c.name] = -action_extra
            break
    return tuple(prefixes), savings
