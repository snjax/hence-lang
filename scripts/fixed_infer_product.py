"""Propose measured token exchanges from Fixed send plans. Lean checks each proposal."""

from fixed_liquidity_rule import field_name


_BALANCE = "balanceOf(address)", 0x70A08231
_PULL = "transferFrom(address,address,uint256)", 0x23B872DD
_PAY = "transfer(address,uint256)", 0xA9059CBB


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
        case ("div", ("mul", ("mul", ("sub", "last", "first"), ("lit", fee)) as net, "reserve"),
              ("add", ("mul", "first", ("lit", scale)), again)):
            if (net == again and 0 < scale and fee <= scale and
                    ("lt", ("lit", 0), paid) in guards and ("le", ("arg", 1), paid) in guards):
                return str(fee), str(scale)
    return None


def infer(row, slots):
    """Return (method, src, dst, fee, scale) in --product syntax, or None."""
    if not isinstance(row, dict) or row.get("types") != ["uint256", "uint256"]:
        return None
    if row.get("reads") != [0, 1, 3] or row.get("writes") or row.get("effect"):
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
