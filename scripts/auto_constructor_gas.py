"""Estimate the Auto constructor budget. Lean checks the complete number."""

import auto_batch
import auto_creation_gas
import auto_parameter
from gas_meter import intrinsic


def _operand(index):
    return 2 if index is None else 6


def _source(kind, value):
    if kind == "arg":
        return 6
    if kind == "sender":
        return 2
    if kind in ("lit", "addr"):
        return 3 if value else 2
    raise ValueError("unknown Auto initializer source")


def _schedule(data, image):
    cost = sum(_operand(a) + _operand(b) + 16 for a, b in auto_batch.distinct(data))
    for _, name, kind, n, prior in auto_batch.schedule(data):
        cost += _source(kind, n) + 22100
        if isinstance(name, tuple):
            owner = _operand(name[2][1])
            cost += 9 + owner + 3
            cost += sum(owner + _operand(who) + 3 + _source(k, v) + 8 for who, k, v in prior)
        else:
            cost += 3 if image.slots[name] else 2
    return cost


def limit(data, image, init):
    """A single total for all suffixes of the ABI width, excluding accessFee."""
    if "constructor" not in data:
        return auto_creation_gas.limit(init, image.runtime)
    inputs = data["constructor"]["inputs"]
    n = len(image.runtime)
    width = 32 * len(inputs)
    base = intrinsic(init) + 32000 + 2 * ((len(init) + width + 31) // 32) + 16 * width
    words = (n + width + 31) // 32
    copy = 3 + 6 * words + words * words // 512
    if auto_parameter.batch(data):
        execution = 29 + 9 + copy + 25 * inputs.count("address") + _schedule(data, image) + 5
    else:
        execution = 26 + 17 + copy + (22 if inputs == ["address"] else 0) + 3 + 22100 + 2
    return base + execution + 200 * n
