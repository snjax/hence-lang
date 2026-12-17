"""Untrusted proposals for the liquidity rules checked by Lean's verify_* tactics."""
import re

from fixed_liquidity_rule import CALLER, field_name


_BALANCE = ("balanceOf(address)", "self")
_TOTAL = ("totalSupply()",)
_PULL = ("transferFrom(address,address,uint256)", "sender", "self")
_SEND = ("transfer(address,uint256)", "sender")
_SEED = ((*_PULL, "arg0"), (*_PULL, "arg1"))
_RESERVES = (_BALANCE, _BALANCE)
_COMPUTED = object()
_DEPOSIT = ((*_PULL, _COMPUTED),) * 2
_WITHDRAW = ((*_SEND, _COMPUTED),) * 2

# One role per call, in transcript order. Repeated roles must resolve to the
# same scalar slot. The absence of an LP token implies a local caller write.
_FLOWS = {
    _SEED: ("seed", "xy"),
    (_BALANCE, _TOTAL, *_SEED, (*_SEND, "arg0")): ("seed", "llxyl"),
    (*_RESERVES, *_DEPOSIT): ("add", "xyxy"),
    (*_RESERVES, *_DEPOSIT, (*_SEND, "arg0")): ("add", "xyxyl"),
    (*_RESERVES, *_WITHDRAW): ("remove", "xyxy"),
    (*_RESERVES, (*_PULL, "arg0"), *_WITHDRAW): ("remove", "xylxy"),
}


def _request(step):
    # Temporary IDs depend on the guards and arithmetic preceding the CALL.
    args = (_COMPUTED if re.fullmatch(r"temp[0-9]+", a) else a for a in step["args"])
    return (step["signature"], *args)


def infer(row, slots, account):
    """Suggest (side, method, x, y, lp, supply) for one Fixed calls row.

    Only infer roles and the shape of the flow. Lean must still prove the
    preconditions, rounding and actual changes to supply and balances.
    """
    try:
        steps = [row, *row.get("following", [])]
        side, roles = _FLOWS[tuple(map(_request, steps))]
        if row["types"] != ["uint256"] * (2 if side == "seed" else 3):
            return None
        if row.get("reads", []) != ([] if roles == "xy" else [0, 1]) or row.get("writes"):
            return None
        fields = {}
        for role, step in zip(roles, steps, strict=True):
            i = step["target"]
            if type(i) is not int or not 0 <= i < len(slots):
                return None
            if fields.setdefault(role, slots[i]) != slots[i]:
                return None

        # The sender cell is exported as a pseudo-slot after the scalars.
        # An unrelated book can also exist alongside an external LP token.
        writes = [i for i, _ in row["effect"]["writes"]]
        if any(type(i) is not int for i in writes):
            return None
        local = "l" not in fields
        if local:
            if (type(row.get("senderBase")) is not int or row["senderBase"] != len(slots)
                    or account is None or account in slots):
                return None
            writes.remove(len(slots))
            fields["l"] = account
        supply, = writes
        if not 0 <= supply < len(slots):
            return None
        x, y, lp = fields["x"], fields["y"], fields["l"]
        names = (x, y, lp, slots[supply])
        if len(set(names)) != 4 or not all(map(field_name, (*names, row["name"]))):
            return None
        return side, row["name"], x, y, lp + CALLER if local else lp, slots[supply]
    except (KeyError, TypeError, ValueError):
        return None
