"""Bind ordered raw direct requests to closed Lean literals."""
import json
import re

from verify import byte_literal


def _object(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate request field")
    return result


def read(path):
    return _requests(json.loads(path.read_text(), object_pairs_hook=_object))


def history(path):
    """The empty history checks deployment. An empty key sample is still an error."""
    rows = json.loads(path.read_text(), object_pairs_hook=_object)
    if not isinstance(rows, list):
        raise ValueError("--requests needs a list of calls")
    return _requests(rows) if rows else []


def _requests(rows):
    if not isinstance(rows, list) or not rows:
        raise ValueError("--pair-scope needs a nonempty list of requests")
    result = []
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or set(row) not in ({"from", "data"}, {"from", "data", "value"}):
            raise ValueError(f"request {i} needs from, data and optionally value")
        sender, data, value = row["from"], row["data"], row.get("value", 0)
        if not isinstance(sender, str) or not re.fullmatch(r"0x[0-9a-fA-F]{40}", sender):
            raise ValueError(f"request {i} needs a 20-byte from address")
        if not isinstance(data, str) or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})*", data):
            raise ValueError(f"request {i} needs hex calldata")
        if isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", value):
            value = int(value, 16)
        if type(value) is not int or not 0 <= value < 2**256:
            raise ValueError(f"request {i} needs uint256 value")
        result.append((int(sender, 16), value, bytes.fromhex(data[2:])))
    return result


def literals(rows, *, compact=False):
    # Use the cheaper closed byte terms for native histories. Keep old
    # package bindings and their kernel reduction costs unchanged.
    encode = byte_literal if compact else list
    return ",\n  ".join(f"⟨{sender}, {value}, {encode(data)}⟩" for sender, value, data in rows)
