"""Propose measured token exchanges from Fixed send plans. Lean checks each proposal."""

from fixed_liquidity_rule import field_name


_BALANCE = "balanceOf(address)", 0x70A08231
_PULL = "transferFrom(address,address,uint256)", 0x23B872DD
_PAY = "transfer(address,uint256)", 0xA9059CBB


def _coefficient(product, *factors):
    """Match exactly the requested factors and one literal, in any order."""
    atoms, todo = [], [product]
    while todo:
        match todo.pop():
            case ("mul", x, y):
                # A shared temp can appear twice. Stop before expanding an
                # oversized tree, even when the input plan itself is short.
                if len(atoms) + len(todo) >= len(factors):
                    return None
                todo.extend((x, y))
            case atom:
                atoms.append(atom)
    for factor in factors:
        if factor not in atoms:
            return None
        atoms.remove(factor)
    match atoms:
        case [("lit", n)]:
            return n
    return None


def _pricing(steps, amount):
    # Read replies and checked arithmetic append temps. A guard or an
    # acknowledged transfer does not. Resolve only previously defined temps.
    temps, guards = {}, []

    def resolve(source):
        kind, index = source
        if type(index) is not int or not 0 <= index < 2**256:
            raise ValueError
        if kind == "temp":
            return temps[f"temp{index}"]
        if kind in ("arg", "lit", "slot", "caller", "time"):
            return kind, index
        raise ValueError

    for step, reply in zip(steps, ("first", "reserve", None, "last", None), strict=True):
        for op, lhs, rhs in step.get("before", []):
            term = op, resolve(lhs), resolve(rhs)
            if op in ("lt", "le", "eq"):
                guards.append(term)
            elif op in ("add", "sub", "mul", "div"):
                temps[f"temp{len(temps)}"] = term
            else:
                return None
        if reply:
            temps[f"temp{len(temps)}"] = reply

    paid = temps[amount]
    # Match the quotient paid to the caller, not an unrelated calculation
    # containing the same literals. In particular, use measured input, not arg0.
    match paid:
        case ("div", numerator, ("add", a, b)):
            received = ("sub", "last", "first")
            fee = _coefficient(numerator, received, "reserve")
            if (fee is None or ("lt", ("lit", 0), paid) not in guards or
                    ("le", ("arg", 1), paid) not in guards):
                return None
            for base, net in ((a, b), (b, a)):
                scale = _coefficient(base, "first")
                if scale and fee <= scale and _coefficient(net, received) == fee:
                    return str(fee), str(scale)
    return None


def infer(row, slots):
    """Return (method, src, dst, fee, scale) in --product syntax, or None."""
    if not isinstance(row, dict) or row.get("types") != ["uint256", "uint256"]:
        return None
    if row.get("reads") != [0, 1, 3] or row.get("writes"):
        return None
    # A guard before the first CALL also exports a continuation, even for
    # `unchanged s`. Only the exact empty continuation is a pure exchange.
    if "effect" in row and row["effect"] != {"tests": [], "writes": [], "logs": []}:
        return None
    try:
        steps = [row, *row["following"]]
        _, reserve, _, _, payout = steps
        x, y = row["target"], reserve["target"]
        method, src, dst = row["name"], slots[x], slots[y]
        if src == dst or not all(field_name(name) for name in (method, src, dst)):
            return None
        recipient, amount = payout["args"]
        if recipient != "sender":
            return None
        expected = (
            (x, _BALANCE, ["self"]),
            (y, _BALANCE, ["self"]),
            (x, _PULL, ["sender", "self", "arg0"]),
            (x, _BALANCE, ["self"]),
            (y, _PAY, ["sender", amount]),
        )
        for step, (target, abi, args) in zip(steps, expected, strict=True):
            if (type(step["target"]) is not int or target < 0 or step["target"] != target or
                    (step["signature"], step["tag"]) != abi or step["args"] != args):
                return None
        rate = _pricing(steps, amount)
        return (method, src, dst, *rate) if rate else None
    except (KeyError, IndexError, TypeError, ValueError):
        return None
