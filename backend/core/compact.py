"""Sharing after scheduling, before the code gets its addresses and gas bounds."""
from collections import Counter, defaultdict

from . import evm, ir


def settled(item):
    """Whether the hints say the same about this place in every copy: a branch after a test, or a constant for the lock."""
    if item[1] == "store":
        inst = item[2]
        return inst.attrs["family"].split("+")[0] == ir.LOCK and isinstance(inst.args[-1], int)
    return item[1] == "guard"


def returns(items, entries):
    """Blocks that end the call in the same way stand once, and no jump is added: the other names get the same address.

    share_tails has split all instructions. Entries of methods and return points of calls are looked at. A block that code
    before it falls into stays, and so does one with a call, which the hints describe. A name of the kind "data" is the
    address of what follows, here the JUMPDEST of the block that stays, so the code and the hints agree about it.
    """
    ends = {b"\x56", b"\x00", b"\xf3", b"\xfd", b"\xfe"}
    aliases, removed, seen = defaultdict(list), set(), {}
    for i, item in enumerate(items):
        if item[0] != "label" or item[1] not in entries and "/back~" not in item[1]:
            continue
        body = []
        for j in range(i+1, len(items)):
            x = items[j]
            if x[0] == "at" and settled(x):
                continue
            if not isinstance(x, bytes) and x[0] not in ("ref", "hole"):
                break
            body.append(x)
            if x in ends:
                if x in (b"\xf3", b"\x00"):
                    at = seen.setdefault(tuple(body), i)
                    if at != i and i and isinstance(items[i-1], bytes) and items[i-1] in ends:
                        aliases[at].append(("data", item[1]))
                        removed.update(range(i, j+1))
                break
    if not aliases:
        return items
    return [x for i, item in enumerate(items) if i not in removed for x in (*aliases.get(i, ()), item)]


def adjacent(items):
    """Of labels directly behind each other only the first keeps its JUMPDEST. The others are names of the same place.

    So are names between them, such as those from `returns`: a call may come back to one, so it has to name the JUMPDEST too.
    """
    out = []
    for x in items:
        at = len(out)
        while x[0] == "label" and at and out[at-1][0] == "data" and len(out[at-1]) == 2:
            at -= 1
        if x[0] == "label" and at and out[at-1][0] == "label":
            out[at-1:] = [*out[at:], ("data", x[1]), out[at-1]]
        else:
            out.append(x)
    return out


def swap_top(args, depth):
    """The arguments with the first one and the one at this depth in each other's place."""
    return args if not depth else (args[depth], *args[1:depth], args[0], *args[depth+1:])


def argument_order(methods, shares):
    """The functions before whose calls two arguments change places at least twice, and the depth of the second one.

    Only moves among the arguments count, since a deeper one changes what the caller keeps as well. A search has statements
    about its own order, so it stays.
    """
    votes = defaultdict(Counter)
    for routine in (*methods.values(), *shares.values()):
        for block in routine.code.values():
            for before, item in zip(block, block[1:]):
                if not isinstance(before, bytes) or not before or isinstance(item, bytes) or item[0] != "op" or item[1] not in ("invoke", "perform"):
                    continue
                callee, last = item[2].attrs["function"], list(evm.disassemble(before))[-1][1]
                if last.startswith("swap") and int(last[4:]) < len(item[2].args) and not shares[callee].g.method.states:
                    votes[callee][int(last[4:])] += 1
    return {name: depth for name, counts in votes.items() for depth, n in counts.most_common(1) if n >= 2}
